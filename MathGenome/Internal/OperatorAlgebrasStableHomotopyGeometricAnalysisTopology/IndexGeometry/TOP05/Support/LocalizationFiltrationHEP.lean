import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.LocalizationFiltrationHEP
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.LocalizationFiltration

noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory JointGeometry.Spectra.Specs
open scoped OnePoint unitInterval MonObj
namespace IndexGeometry.TOP05.StrictBordismLocalization.Extension
open OrthogonalSpec ConvolutionSpec IndexGeometry.TOP05.Sequential StructuredBordismSpec
open Spaces SpaceBridge Topology TopologicalSpace Attachment LevelModel
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open private smashQ smashBase from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
open private continuous_kprod_lift_left continuous_kprod_lift_right from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
/- A profile records the ordered distances of the letters from the attaching edge,
padded with zeros and with coordinate zero equal to one. Max-min convolution
combines the distances of two factors. The zero sequence absorbs multiplication
and serves as the smash basepoint. The profile need only be unique off the
basepoint of the algebra. -/
namespace Profile
abbrev T := ℕ → I
def e : T := fun i => if i = 0 then 1 else 0
def atom (t : I) : T := fun i => if i = 1 then σ t else e i
def join (x y : T) : T := fun n =>
  (Finset.HasAntidiagonal.antidiagonal n).sup fun p => min (x p.1) (y p.2)

lemma cont : Continuous (fun z : T × T => join z.1 z.2) := by
  apply continuous_pi
  intro n
  unfold join
  apply Continuous.finset_sup_apply
  intro i _
  fun_prop

lemma lower (x y : T) (i j : ℕ) : min (x i) (y j) ≤ join x y (i+j) :=
  Finset.le_sup (f := fun p : ℕ × ℕ => min (x p.1) (y p.2))
    (Finset.HasAntidiagonal.mem_antidiagonal.mpr (show (i,j).1 + (i,j).2 = _ from rfl))

lemma attain (x y : T) (n : ℕ) :
    ∃ i j, i+j = n ∧ join x y n = min (x i) (y j) := by
  obtain ⟨⟨i,j⟩,hm,h⟩ := Finset.exists_mem_eq_sup (Finset.HasAntidiagonal.antidiagonal n)
    (show (Finset.HasAntidiagonal.antidiagonal n).Nonempty from ⟨(n,0),Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl⟩)
    (fun p => min (x p.1) (y p.2))
  exact ⟨i,j,Finset.HasAntidiagonal.mem_antidiagonal.mp hm,h⟩

lemma swap (x y : T) : join x y = join y x := by
  suffices ∀ a b, join a b ≤ join b a from le_antisymm (this x y) (this y x)
  intro a b n
  obtain ⟨i,j,rfl,h⟩ := attain a b n
  rw [h,min_comm,add_comm]
  exact lower _ _ _ _

lemma assoc (x y z : T) : join (join x y) z = join x (join y z) := by
  suffices ∀ a b c, join (join a b) c ≤ join a (join b c) by
    refine le_antisymm (this x y z) ?_
    rw [swap x,swap y z,swap (join x y),swap x y]
    exact this z y x
  intro a b c n
  obtain ⟨k,l,rfl,h⟩ := attain (join a b) c n
  obtain ⟨i,j,rfl,h'⟩ := attain a b k
  rw [h,h',min_assoc,add_assoc]
  exact (min_le_min_left _ (lower b c j l)).trans (lower _ _ _ _)

lemma left (x : T) : join e x = x := by
  funext n
  apply le_antisymm
  · obtain ⟨i,j,rfl,h⟩ := attain e x n
    rw [h]
    by_cases hi : i = 0
    · rw [hi,zero_add]; exact min_le_right _ _
    · rw [e,ite_eq_right hi]; exact min_le_of_left_le bot_le
  · have hh := lower e x 0 n
    rw [zero_add, min_eq_right (show x n ≤ e 0 from le_top)] at hh
    exact hh

lemma right (x : T) : join x e = x := by rw [swap,left]
lemma absorb (x : T) : join (fun _ => 0) x = (fun _ => 0) := by
  funext n
  obtain ⟨i,j,rfl,h⟩ := attain (fun _ => 0) x n
  exact h.trans (min_eq_left bot_le)

def scalar : Objects.{0} :=
  ⟨based T (fun _ => 0), inferInstanceAs (UCompactlyGeneratedSpace.{0} T),
    weakHausdorff_of_t2 (A := T)⟩
abbrev L := scalar.val
abbrev decorated (X : Sp.{0}) := orthTensor scalar X
abbrev mark (X : Sp.{0}) (t : T) : X ⟶ decorated X := orthTag scalar X t
open Convolution (pairing postPair)
variable {A : Sp.{0}} (F : Pairing A A A) (a b : ℕ)

def raw (x : L × A.val.level a) (y : L × A.val.level b) :=
  smashPoint L (A.val.level (a+b)) (join x.1 y.1) (F.pair a b x.2 y.2)

lemma rawL (x : L × A.val.level a) (y : L × A.val.level b)
    (hx : x.1 = L.point ∨ x.2 = (A.val.level a).point) :
    raw F a b x y = (smash L (A.val.level (a+b))).point := by
  apply smashBase
  rcases hx with e|e
  · left
    rw [e]
    exact absorb _
  · right
    rw [e,F.left]

lemma rawR (x : L × A.val.level a) (y : L × A.val.level b)
    (hy : y.1 = L.point ∨ y.2 = (A.val.level b).point) :
    raw F a b x y = (smash L (A.val.level (a+b))).point := by
  apply smashBase
  rcases hy with e|e
  · left
    rw [e]
    rw [swap]; exact absorb _
  · right
    rw [e,F.right]

def pair : smash L (A.val.level a) → smash L (A.val.level b) → smash L (A.val.level (a+b)) :=
  Quot.lift (fun x => Quot.lift (raw F a b x) (fun y z h =>
    (rawR F a b x y h.1).trans (rawR F a b x z h.2).symm)) (by
      intro x y h
      funext z
      induction z using Quot.inductionOn with
      | h z => exact (rawL F a b x z h.1).trans (rawL F a b y z h.2).symm)

def pairs : Pairing (decorated A) (decorated A) (decorated A) where
  pair := pair F
  cont a b := by
    let X := A.val.level a
    let Y := A.val.level b
    let U := product L X
    let V := product L Y
    letI : UCompactlyGeneratedSpace.{0} U := prodCG L X
    letI : UCompactlyGeneratedSpace.{0} V := prodCG L Y
    letI := prodCG U V
    apply continuous_kprod_lift_left (smashQ L X)
    apply continuous_kprod_lift_right (smashQ L Y)
    have hx := (rawPair L X).comp (rawPair U V).fst
    have hy := (rawPair L Y).comp (rawPair U V).snd
    have ht := cont.comp (hx.fst.prodMk hy.fst)
    exact (smashQ L (A.val.level (a+b))).continuous.comp (mkPair
      ht ((F.cont a b).comp (mkPair hx.snd hy.snd)))
  left a b y := by
    obtain ⟨y,rfl⟩ := (smashQ L (A.val.level b)).surjective y
    exact rawL F a b (L.point,_) y (.inl rfl)
  right a b x := by
    obtain ⟨x,rfl⟩ := (smashQ L (A.val.level a)).surjective x
    exact rawR F a b x (L.point,_) (.inl rfl)
  nat := by
    intro a b c e i j x y
    obtain ⟨x,rfl⟩ := (smashQ L (A.val.level a)).surjective x
    obtain ⟨y,rfl⟩ := (smashQ L (A.val.level b)).surjective y
    exact congrArg (smashPoint L _ (join x.1 y.1)) (F.nat i j x.2 y.2)
open Cone (Joint)
variable [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}]
    {d : ∀ A B : Sp.{0}, Day A B (A ⊗ B)}
    {s : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n}
    {A : Sp.{0}}
lemma tags (A : Sp.{0}) : Joint (mark A) := by
  intro T f g e
  apply Map.ext
  funext n
  apply BasedMap.ext
  intro x
  obtain ⟨⟨t,y⟩,rfl⟩ := (smashQ L (A.val.level n)).surjective x
  exact congrArg (fun k : A ⟶ T => (show Map _ _ from k).level n y) (e t)

variable [MonObj A] (d)
abbrev mul (A : Sp.{0}) [MonObj A] : decorated A ⊗ decorated A ⟶ decorated A :=
  Convolution.liftPair (d _ _) (pairs (postPair (pairing (d A A)) (show Map _ _ from μ[A])))

variable {d}
lemma tagMul (h : Coherent d s) (t u : T) :
    (mark A t ⊗ₘ mark A u) ≫ mul d A = μ[A] ≫ mark A (join t u) := by
  apply Convolution.extP (d _ _)
  intro a b x y
  change (Convolution.liftPair (d _ _) (pairs (postPair (pairing (d A A))
    (show Map _ _ from μ[A])))).level _
      ((show Map _ _ from (mark A t ⊗ₘ mark A u)).level _ ((d A A).p a b x y)) = _
  rw [h.2.2.1 _ _ _ _ (mark A t) (mark A u),
    Convolution.liftP]
  rfl

@[instance_reducible] def ring (A : Sp.{0}) [MonObj A] (h : Coherent d s) :
    MonObj (decorated A) where
  one := η[A] ≫ mark A e
  mul := mul d A
  one_mul := by
    apply Joint.left h (tags A) _
    intro t
    rw [leftUnitor_naturality,← MonObj.one_mul A]
    simp only [← id_tensorHom,← tensorHom_id,tensorHom_comp_tensorHom_assoc,
      Category.comp_id,Category.id_comp,Category.assoc]
    have e := congrArg (fun f => (η[A] ⊗ₘ 𝟙 A) ≫ f) (tagMul (A := A) h e t)
    rw [tensorHom_comp_tensorHom_assoc,Category.id_comp,left] at e
    exact e
  mul_one := by
    apply Joint.right h (tags A) _
    intro t
    rw [rightUnitor_naturality,← MonObj.mul_one A]
    simp only [← id_tensorHom,← tensorHom_id,tensorHom_comp_tensorHom_assoc,
      Category.comp_id,Category.id_comp,Category.assoc]
    have e := congrArg (fun f => (𝟙 A ⊗ₘ η[A]) ≫ f) (tagMul (A := A) h t e)
    rw [tensorHom_comp_tensorHom_assoc,Category.id_comp,right] at e
    exact e
  mul_assoc := by
    apply Joint.tensor h (Joint.tensor h (tags A) (tags A)) (tags A)
    rintro ⟨⟨t,u⟩,v⟩
    have e := congrArg (fun f => (μ[A] ⊗ₘ 𝟙 A) ≫ f) (tagMul (A := A) h (join t u) v)
    have e' := congrArg (fun f => (𝟙 A ⊗ₘ μ[A]) ≫ f) (tagMul (A := A) h t (join u v))
    simp only [tensorHom_comp_tensorHom_assoc,Category.id_comp] at e e'
    simp only [← tensorHom_id,← id_tensorHom,tensorHom_comp_tensorHom_assoc,
      Category.comp_id,tagMul h,associator_naturality_assoc]
    rw [e,e',tensorHom_id,id_tensorHom,MonObj.mul_assoc_assoc,Profile.assoc]

theorem comm (A : Sp.{0}) [MonObj A] [IsCommMonObj A] (h : Coherent d s) :
    letI := ring A h
    IsCommMonObj (decorated A) := by
  letI := ring A h
  constructor
  change (β_ _ _).hom ≫ mul d A = mul d A
  apply Joint.tensor h (tags A) (tags A)
  rintro ⟨t,u⟩
  rw [BraidedCategory.braiding_naturality_assoc,tagMul h,tagMul h,
    IsCommMonObj.mul_comm_assoc,swap]

theorem strict (A : Sp.{0}) [MonObj A] (h : Coherent d s) :
    letI := ring A h
    IsMonHom (mark A e) := by
  letI := ring A h
  refine ⟨rfl,?_⟩
  change μ[A] ≫ mark A e = (mark A e ⊗ₘ mark A e) ≫ mul d A
  rw [tagMul h,left]

variable {S : Submonoid ℤ} (M : Model s A S)

lemma atom_one : atom 1 = e := by
  funext i
  by_cases hi : i = 1
  · simp [atom,hi,e]
  · simp [atom,hi]

def decorate (q : ℕ) (hq : (q : ℤ) ∈ S) :
    BasedMap (Y q) ((decorated M.X).val.level 1) := by
  let f : Raw → T := Sum.elim (fun z => atom z.1) (fun _ => atom 0)
  let g : Raw → smash L (M.X.val.level 1) := fun z =>
    smashPoint L _ (f z) (M.attach q hq (Quot.mk (Rel q) z))
  have hf : Continuous f := by
    apply continuous_sum_dom.mpr
    refine ⟨continuous_pi fun i => ?_,continuous_const⟩
    change Continuous (fun p : I × K => atom p.1 i)
    by_cases hi : i = 1
    · simp only [atom,hi,ite_true]
      fun_prop
    · simp only [atom,hi,ite_false]
      exact continuous_const
  have hg : Continuous g := by
    let B := based (ULift.{0} Bool) (ULift.up false)
    let : CompactSpace B := inferInstanceAs (CompactSpace (ULift.{0} Bool))
    let : T2Space B := inferInstanceAs (T2Space (ULift.{0} Bool))
    let : T2Space K := JointGeometry.RelativeExcision.SuspensionPairs.suspension_t2 B
    let : CompactSpace K := by
      change CompactSpace (suspension B)
      exact isQuotientMap_quot_mk.surjective.compactSpace continuous_quot_mk
    exact (smashQ L _).continuous.comp (mkPair hf
      ((M.attach q hq).hom.continuous.comp continuous_quot_mk))
  refine ⟨⟨Quot.lift g ?_,continuous_quot_lift _ hg⟩,smashBase (.inr (M.attach q hq).point_eq)⟩
  intro x y h
  unfold g
  rw [Quot.sound h]
  cases h with
  | glue x => rfl
  | base t =>
    exact (smashBase (.inr (M.attach q hq).point_eq)).trans
      (smashBase (.inr (M.attach q hq).point_eq)).symm

def model (h : Coherent d s) : Model s A S where
  X := decorated M.X
  mon := ring M.X h
  comm := comm M.X h
  k := M.k ≫ mark M.X e
  hom := by
    letI := ring M.X h
    letI := strict M.X h
    infer_instance
  attach := decorate M
  edge q hq := by
    apply BasedMap.ext
    intro x
    change smashPoint L _ (atom 1) (M.attach q hq (track q 1 x)) = _
    rw [atom_one]
    exact congrArg (smashPoint L _ e) (congrArg (fun f : BasedMap K _ => f x) (M.edge q hq))

end Profile
variable [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}]
    {d : ∀ A B : Sp.{0}, Day A B (A ⊗ B)}
    {s : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n}
    {A : Sp.{0}} [MonObj A] {S : Submonoid ℤ}
namespace Motion
omit [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}]
open private run run_zero run_bottom from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.LocalizationFiltration
/- Slide all cylinders at once. The path algebra below makes this operation
jointly continuous in the time and the point by the initiality of the model. -/
def slide (q : ℕ) : C(I × Y q,Y q) := by
  let F : C(I × Raw,Y q) :=
    ⟨fun p => Sum.elim (fun z => track q (run p.1 z.1) z.2) (tip q) p.2,by
      have ht : Continuous (fun p : I × K => track q p.1 p.2) :=
        continuous_quot_mk.comp continuous_inl
      have hh : Continuous (fun p : I × K => tip q p.2) :=
        (tip q).hom.continuous.comp continuous_snd
      have hc : Continuous (fun p : I × I × K => track q (run p.1 p.2.1) p.2.2) :=
        ht.comp ((show Continuous (fun p : I × I × K => run p.1 p.2.1) by
          unfold run; fun_prop).prodMk continuous_snd.snd)
      exact ((continuous_sumElim.2 ⟨hc,hh⟩).comp
        Homeomorph.prodSumDistrib.continuous).congr (by rintro ⟨u,z|x⟩ <;> rfl)⟩
  apply liftInterval (r := Rel q) F
  intro t a b h
  cases h with
  | glue x =>
    change track q (run t 0) x = tip q (degMap q x)
    rw [run_bottom]
    exact Quot.sound (.glue x)
  | base u => exact ((track q (run t u)).point_eq).trans (tip q).point_eq.symm

lemma start (q : ℕ) (x : Y q) : slide q (0,x) = x := by
  obtain ⟨⟨t,x⟩|x⟩ := x
  · exact congrArg (fun z => track q z x) (run_zero t)
  · rfl

lemma reach (u t : I) (h : (σ t).val ≤ u.val/2) : run u t = 1 := by
  change 1 - t.val ≤ _ at h
  exact Set.projIcc_of_right_le _ (le_min (by linarith [u.property.2]) (by linarith))

abbrev D := I ⊕ Unit
def param : Objects.{0} :=
  ⟨based D (.inr ()),inferInstanceAs (UCompactlyGeneratedSpace.{0} D),
    weakHausdorff_of_t2 (A := D)⟩
abbrev paths (X : Sp.{0}) := orthCotensor param X
abbrev atTime (X : Sp.{0}) (t : I) : paths X ⟶ X := orthRead param X (.inl t)
variable {X : Sp.{0}}
def path {B : BasedSpace.{0}} (f : C(I,B)) : mappingSpace param.val B :=
  (show BasedMap param.val B from
    ⟨⟨Sum.elim f (fun _ => B.point),continuous_sum_dom.mpr ⟨f.continuous,continuous_const⟩⟩,rfl⟩)
lemma ext {B : BasedSpace.{0}} {x y : mappingSpace param.val B}
    (h : ∀ t : I, (show BasedMap param.val B from x) (.inl t) =
      (show BasedMap param.val B from y) (.inl t)) : x = y := by
  apply BasedMap.ext
  rintro (t|⟨⟩)
  · exact h t
  · exact (readPoint param B x).trans (readPoint param B y).symm
lemma path_cont {B : BasedSpace.{0}} {Z : Type} [TopologicalSpace Z]
    [UCompactlyGeneratedSpace.{0} Z] (f : Z → C(I,B))
    (h : Continuous (fun p : Z × I => f p.1 p.2)) :
    Continuous (fun z => path (f z)) := by
  apply (mapTest param.property _).mpr
  intro T a z
  have hc : Continuous (fun p : Z × Unit => B.point) := continuous_const
  have hh : Continuous (fun p : Z × D => (show BasedMap param.val B from path (f p.1)) p.2) :=
    ((continuous_sumElim.2 ⟨h,hc⟩).comp Homeomorph.prodSumDistrib.continuous).congr
      (by rintro ⟨x,t|u⟩ <;> rfl)
  exact hh.comp (z.continuous.prodMk a.continuous)

def read (n : ℕ) (t : I) := (show Map _ _ from atTime X t).level n

lemma read_cont (n : ℕ) :
    Continuous (fun p : (paths X).val.level n × I => read (X := X) n p.2 p.1) := by
  have := ((paths X).property.convenient n).1
  have := compactLeft I ((paths X).val.level n)
  suffices Continuous (fun p : I × (paths X).val.level n => read (X := X) n p.1 p.2) from
    this.comp continuous_swap
  apply continuous_from_uCompactlyGeneratedSpace.{0}
  intro T g
  exact readCont param _ T ⟨_,continuous_inl.comp g.continuous.fst⟩ ⟨_,g.continuous.snd⟩

def constant (X : Sp.{0}) : Map X (paths X) where
  level n := by
    have := (X.property.convenient n).1
    exact ⟨⟨fun x => path (ContinuousMap.const I x),path_cont _ continuous_fst⟩,
      ext fun _ => rfl⟩
  natural i x := ext fun _ => rfl

def pairs (F : Pairing X X X) : Pairing (paths X) (paths X) (paths X) where
  pair a b x y := path ⟨fun t => F.pair a b (read (X := X) a t x) (read (X := X) b t y),
    (F.cont a b).comp (mkPair ((show BasedMap param.val _ from x).hom.continuous.comp continuous_inl)
      ((show BasedMap param.val _ from y).hom.continuous.comp continuous_inl))⟩
  cont a b := by
    let U := (paths X).val.level a
    let V := (paths X).val.level b
    letI := prodCG U V
    apply path_cont
    have := compactLeft I (product U V)
    have hx := (rawPair U V).comp (continuous_snd (X := I))
    exact ((F.cont a b).comp (mkPair ((read_cont (X := X) a).comp (hx.fst.prodMk continuous_fst))
      ((read_cont (X := X) b).comp (hx.snd.prodMk continuous_fst)))).comp continuous_swap
  left a b y := ext fun t => F.left _ _ _
  right a b x := ext fun t => F.right _ _ _
  nat i j x y := ext fun t => F.nat i j _ _

lemma joint {W : Sp.{0}} {f g : W ⟶ paths X}
    (h : ∀ t, f ≫ atTime X t = g ≫ atTime X t) : f = g := by
  apply Map.ext
  funext n
  apply BasedMap.ext
  intro x
  apply ext
  intro t
  exact congrArg (fun k : W ⟶ X => (show Map _ _ from k).level n x) (h t)

open private leftLaw rightLaw assocLaw commLaw from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.LocalizationFiltration
open Convolution (pairing postPair)
section
variable [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}]
    {d : ∀ A B : Sp.{0}, Day A B (A ⊗ B)}
    {s : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n}
    [MonObj X]
abbrev constMap (X : Sp.{0}) : X ⟶ paths X := constant X
abbrev mul (d : ∀ A B : Sp.{0}, Day A B (A ⊗ B)) (X : Sp.{0}) [MonObj X] :
    paths X ⊗ paths X ⟶ paths X :=
  Convolution.liftPair (d _ _) (pairs (postPair (pairing (d X X)) (show Map _ _ from μ[X])))

lemma eval_mul (h : Coherent d s) (t : I) :
    mul d X ≫ atTime X t = (atTime X t ⊗ₘ atTime X t) ≫ μ[X] := by
  apply Convolution.extP (d _ _)
  intro a b x y
  change read (X := X) _ t
    ((Convolution.liftPair (d _ _) (pairs (postPair (pairing (d X X))
      (show Map _ _ from μ[X])))).level _ ((d _ _).p a b x y)) =
    (show Map _ _ from μ[X]).level _
      ((show Map _ _ from (atTime X t ⊗ₘ atTime X t)).level _ ((d _ _).p a b x y))
  rw [Convolution.liftP,h.2.2.1 _ _ _ _ (orthRead param X (.inl t)) (orthRead param X (.inl t))]
  rfl

lemma eval_const (t : I) : constMap X ≫ atTime X t = 𝟙 X := by
  apply Map.ext; funext n; apply BasedMap.ext; intro x; rfl

lemma eval_unit (t : I) : (η[X] ≫ constMap X) ≫ atTime X t = η[X] := by
  rw [Category.assoc,eval_const,Category.comp_id]

@[instance_reducible] def ring (X : Sp.{0}) [MonObj X] (h : Coherent d s) :
    MonObj (paths X) where
  one := η[X] ≫ constMap X
  mul := mul d X
  one_mul := joint fun t => leftLaw _ _ _ (eval_unit t) (eval_mul h t)
  mul_one := joint fun t => rightLaw _ _ _ (eval_unit t) (eval_mul h t)
  mul_assoc := joint fun t => assocLaw _ _ (eval_mul h t)

theorem comm (X : Sp.{0}) [MonObj X] [IsCommMonObj X] (h : Coherent d s) :
    letI := ring X h
    IsCommMonObj (paths X) := by
  letI := ring X h
  exact ⟨joint fun t => commLaw (mul d X) _ (eval_mul h t)⟩

theorem strict (X : Sp.{0}) [MonObj X] (h : Coherent d s) :
    letI := ring X h
    IsMonHom (constMap X) := by
  letI := ring X h
  refine ⟨rfl,?_⟩
  change μ[X] ≫ constMap X = (constMap X ⊗ₘ constMap X) ≫ mul d X
  apply joint
  intro t
  rw [Category.assoc,eval_const,Category.assoc,eval_mul h,tensorHom_comp_tensorHom_assoc,
    eval_const,Category.comp_id, id_tensorHom_id, Category.id_comp]
end
end Motion
namespace Motion
open private run run_zero run_bottom from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.LocalizationFiltration
variable (M : Model s A S) (h : Coherent d s)
def moving (q : ℕ) (hq : (q : ℤ) ∈ S) : BasedMap (Y q) ((paths M.X).val.level 1) := by
  have := (cylinderTopology q).2.2.1
  let f (x : Y q) : C(I,M.X.val.level 1) :=
    ⟨fun t => M.attach q hq (slide q (t,x)),(M.attach q hq).hom.continuous.comp
      ((slide q).continuous.comp (continuous_id.prodMk continuous_const))⟩
  refine ⟨⟨fun x => path (f x),path_cont f ((M.attach q hq).hom.continuous.comp
    ((slide q).continuous.comp continuous_swap))⟩,ext fun t => ?_⟩
  exact (M.attach q hq).point_eq

def model : Model s A S where
  X := paths M.X
  mon := ring M.X h
  comm := comm M.X h
  k := M.k ≫ constMap M.X
  hom := by
    letI := ring M.X h
    letI := strict M.X h
    infer_instance
  attach := moving M
  edge q hq := by
    apply BasedMap.ext
    intro x
    apply ext
    intro t
    change M.attach q hq (track q (run t 1) x) = _
    rw [reach t 1 (by simp; linarith [t.property.1])]
    exact congrArg (fun f : BasedMap K _ => f x) (M.edge q hq)

lemma eval_strict (t : I) :
    letI := ring M.X h
    IsMonHom (atTime M.X t) := by
  letI := ring M.X h
  exact ⟨eval_unit t,eval_mul h t⟩
end Motion

lemma preserves_eval {M N : Model s A S} (h : Coherent d s) {f : M.X ⟶ N.X}
    (hf : Preserves M N f) {n} (w : Word A S n) :
    (show Map _ _ from f).level n (interpret d M w) = interpret d N w := by
  have := hf.1
  induction w with
  | old x => exact congrArg (fun k : A ⟶ N.X => (show Map _ _ from k).level _ x) hf.2.1
  | letter q hq x => exact congrArg (fun k : BasedMap (Y q) _ => k x) (hf.2.2 q hq)
  | move i w ih => exact ((show Map _ _ from f).natural i _).trans (congrArg _ ih)
  | @mul a b x y hx hy =>
    exact (preservePair h f a b _ _).trans (congrArg₂ ((products d N).pair a b) hx hy)
variable (h : Coherent d s) (G : FilteredFree d s A S) {n : ℕ}

def liftModel (N : Model s A S) : Map G.model.X N.X := (G.initial N).exists.choose

include h in
lemma lift_eval (N : Model s A S) (w : Word A S n) :
    (liftModel G N).level n (interpret d G.model w) = interpret d N w :=
  preserves_eval h (G.initial N).exists.choose_spec w

def motion (u : I) : G.model.X ⟶ G.model.X :=
  (show G.model.X ⟶ (Motion.model G.model h).X from liftModel G (Motion.model G.model h)) ≫
    Motion.atTime G.model.X u

def flow (u : I) (n : ℕ) := (show Map _ _ from motion h G u).level n
def label (n : ℕ) := (liftModel G (Profile.model G.model h)).level n

lemma flow_cont (n : ℕ) : Continuous (fun p : I × G.model.X.val.level n => flow h G p.1 n p.2) :=
  (Motion.read_cont (X := G.model.X) n).comp
    ((((liftModel G (Motion.model G.model h)).level n).hom.continuous.comp
      continuous_snd).prodMk continuous_fst)

lemma motion_strict (u : I) : IsMonHom (motion h G u) := by
  letI := Motion.ring G.model.X h
  haveI := Motion.eval_strict G.model h u
  haveI := (G.initial (Motion.model G.model h)).exists.choose_spec.1
  unfold motion liftModel
  infer_instance

lemma motion_start : motion h G 0 = 𝟙 G.model.X := by
  apply (G.initial G.model).unique
  · refine ⟨motion_strict h G 0,?_,?_⟩
    · apply Map.ext
      funext n
      apply BasedMap.ext
      intro x
      exact congrArg (fun z => Motion.read (X := G.model.X) n 0 z)
        (lift_eval h G (Motion.model G.model h) (.old x))
    · intro q hq
      apply BasedMap.ext
      intro y
      exact (congrArg (fun z => Motion.read (X := G.model.X) 1 0 z)
        (lift_eval h G (Motion.model G.model h) (.letter q hq y))).trans
        (congrArg (G.model.attach q hq) (Motion.start q y))
  · exact ⟨inferInstance,Category.comp_id _,fun _ _ => rfl⟩
open private run run_zero run_bottom from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.LocalizationFiltration
open Profile (T atom e L)
variable (M : Model s A S)

/- The coordinate indexed by the weight bounds the time to eliminate a letter.
When two words are multiplied, the lower bound for convolution suffices
to put at least one factor into its preceding stage. -/
lemma word_motion (w : Word A S n) :
    ∃ z : T, interpret d (Profile.model M h) w =
        smashPoint L _ z (interpret d M w) ∧
      (∀ i, weight w < i → z i = 0) ∧
      ∀ u : I, ∃ v : Word A S n,
        Motion.read (X := M.X) n u (interpret d (Motion.model M h) w) = interpret d M v ∧
        weight v ≤ weight w ∧ ((z (weight w)).val ≤ u.val / 2 → weight v < weight w) := by
  induction w with
  | old x =>
    refine ⟨e,rfl,fun i hi => ?_,fun u => ⟨.old x,rfl,le_rfl,?_⟩⟩
    · exact ite_eq_right (Nat.ne_of_gt hi)
    · change (1 : ℝ) ≤ _ → _
      intro hu; linarith [u.property.2]
  | letter q hq y =>
    obtain ⟨⟨t,x⟩|x⟩ := y
    · refine ⟨atom t,rfl,fun i hi => ?_,?_⟩
      · change 1 < i at hi
        simp [atom,e,show i ≠ 1 by omega,show i ≠ 0 by omega]
      intro u
      by_cases ht : (σ t).val ≤ u.val/2
      · refine ⟨.old (unitCircle s A x),?_,Nat.zero_le _,fun _ => Nat.zero_lt_one⟩
        change M.attach q hq (track q (run u t) x) = _
        rw [Motion.reach u t ht]
        exact congrArg (fun f : BasedMap K _ => f x) (M.edge q hq)
      · exact ⟨.letter q hq (track q (run u t) x),rfl,le_rfl,fun a => False.elim (ht a)⟩
    · refine ⟨atom 0,rfl,fun i hi => ?_,fun u => ⟨.letter q hq (tip q x),rfl,le_rfl,?_⟩⟩
      · change 1 < i at hi
        simp [atom,e,show i ≠ 1 by omega,show i ≠ 0 by omega]
      · simp only [weight,atom,ite_true,unitInterval.symm_zero]
        intro hu; change (1 : ℝ) ≤ _ at hu; linarith [u.property.2]
  | move i w ih =>
    obtain ⟨z,hz,hb,hu⟩ := ih
    refine ⟨z,?_,hb,?_⟩
    · rw [interpret,hz,interpret]
      rfl
    intro u
    obtain ⟨v,hv,hle,hlt⟩ := hu u
    refine ⟨.move i v,?_,hle,hlt⟩
    rw [interpret,interpret,← hv]
    rfl
  | @mul a b x y hx hy =>
    obtain ⟨z,hz,bz,uz⟩ := hx
    obtain ⟨t,ht,bt,ut⟩ := hy
    refine ⟨Profile.join z t,?_,?_,?_⟩
    · rw [interpret,hz,ht,interpret]
      change (Convolution.liftPair (d _ _) (Profile.pairs (products d M))).level _
        ((d _ _).p _ _ _ _) = _
      rw [Convolution.liftP]
      rfl
    · intro i hi
      obtain ⟨j,k,rfl,hjk⟩ := Profile.attain z t i
      rw [hjk]
      rw [weight] at hi
      by_cases hj : weight x < j
      · rw [bz j hj,min_eq_left (show (0:I) ≤ _ from bot_le)]
      · rw [bt k (by omega),min_eq_right (show (0:I) ≤ _ from bot_le)]
    intro u
    obtain ⟨v,hv,lv,sv⟩ := uz u
    obtain ⟨w,hw,lw,sw⟩ := ut u
    refine ⟨.mul v w,?_,Nat.add_le_add lv lw,?_⟩
    · rw [interpret,interpret,← hv,← hw]
      change Motion.read (X := M.X) _ u
        ((Convolution.liftPair (d _ _) (Motion.pairs (products d M))).level _
          ((d _ _).p _ _ _ _)) = _
      rw [Convolution.liftP]
      rfl
    · rw [weight,weight]
      intro ha
      have hc : min (z (weight x)).val (t (weight y)).val ≤ u.val / 2 :=
        le_trans (show (min (z (weight x)) (t (weight y))).val ≤ _ from
          Profile.lower z t _ _) ha
      rcases min_le_iff.mp hc with hx|hy
      · exact Nat.add_lt_add_of_lt_of_le (sv hx) lw
      · exact Nat.add_lt_add_of_le_of_lt lv (sw hy)

lemma mark_inj {B : BasedSpace.{0}} {x : B} (hx : x ≠ B.point) {z t : T}
    (he : smashPoint L B z x = smashPoint L B t x) : z = t := by
  classical
  let f (p : L × B) : T := if p.2 = B.point then L.point else p.1
  have hf (p : L × B) (hp : p.1 = L.point ∨ p.2 = B.point) : f p = L.point := by
    unfold f; split
    · rfl
    · next h => exact hp.resolve_right h
  let g : smash L B → T := Quot.lift f (fun p q h => (hf p h.1).trans (hf q h.2).symm)
  have hh : f (z,x) = f (t,x) := congrArg g he
  simpa [f,hx] using hh
abbrev stageAt (r n : ℕ) := (G.F r).val.level n
abbrev embed (r n : ℕ) := (G.inc r).level n
abbrev up (r n : ℕ) := (G.step r).level n
lemma embed_up (r : ℕ) (x : stageAt G r n) :
    embed G (r+1) n (up G r n x) = embed G r n x :=
  congrArg (fun f : G.F r ⟶ G.model.X => (show Map _ _ from f).level n x) (G.compat r)

def Valid (x : G.model.X.val.level n) (z : T) :=
  label h G n x = smashPoint L _ z x

lemma dataAt (r : ℕ) (x : stageAt G r n) :
    ∃ z : T, Valid h G (embed G r n x) z ∧ (∀ i, r < i → z i = 0) ∧
      ∀ u : I, ∃ v : Word A S n,
        flow h G u n (embed G r n x) = interpret d G.model v ∧
        weight v ≤ r ∧ ((z r).val ≤ u.val/2 → weight v < r) := by
  obtain ⟨w,hw,he⟩ := (G.image r n _).mp ⟨x,rfl⟩
  rw [← he]
  obtain ⟨z,hz,hb,hu⟩ := word_motion h G.model w
  refine ⟨z,(lift_eval h G _ w).trans hz,fun i hi => hb i (hw.trans_lt hi),?_⟩
  intro u
  obtain ⟨v,hv,hl,hs⟩ := hu u
  refine ⟨v,(congrArg (fun p => Motion.read (X := G.model.X) n u p)
    (lift_eval h G (Motion.model G.model h) w)).trans hv,hl.trans hw,?_⟩
  intro ht
  rcases hw.eq_or_lt with e|l
  · rw [← e] at ht ⊢
    exact hs ht
  · exact hl.trans_lt l

lemma flow_mem (r : ℕ) (x : stageAt G r n) (u : I) :
    flow h G u n (embed G r n x) ∈ Set.range (embed G r n) := by
  obtain ⟨_,_,_,hf⟩ := dataAt h G r x
  obtain ⟨v,hv,hl,_⟩ := hf u
  exact (G.image r n _).mpr ⟨v,hl,hv.symm⟩

lemma flow_down (r : ℕ) (x : stageAt G (r+1) n) (z : T)
    (hz : Valid h G (embed G (r+1) n x) z) (u : I) (hu : (z (r+1)).val ≤ u.val/2) :
    flow h G u n (embed G (r+1) n x) ∈ Set.range (embed G r n) := by
  by_cases hx : embed G (r+1) n x = (G.model.X.val.level n).point
  · rw [hx,(flow h G u n).point_eq]
    exact ⟨_,(embed G r n).point_eq⟩
  obtain ⟨t,ht,_,hf⟩ := dataAt h G (r+1) x
  obtain rfl : z = t := mark_inj hx (hz.symm.trans ht)
  obtain ⟨v,hv,_,hs⟩ := hf u
  exact (G.image r n _).mpr ⟨v,Nat.le_of_lt_succ (hs hu),hv.symm⟩

/- Set-theoretic inverse on the image. Continuity is used only for maps
landing in that image, via the k-subspace condition. -/
def retract (r n : ℕ) : G.model.X.val.level n → stageAt G r n :=
  letI : Nonempty (stageAt G r n) := ⟨(stageAt G r n).point⟩
  Function.invFun (embed G r n)

lemma retract_embed (r : ℕ) (x : stageAt G r n) : retract G r n (embed G r n x) = x :=
  letI : Nonempty (stageAt G r n) := ⟨(stageAt G r n).point⟩
  Function.leftInverse_invFun (G.injective r n) x

lemma embed_retract (r : ℕ) {x : G.model.X.val.level n} (hx : x ∈ Set.range (embed G r n)) :
    embed G r n (retract G r n x) = x :=
  letI : Nonempty (stageAt G r n) := ⟨(stageAt G r n).point⟩
  Function.invFun_eq hx

lemma retract_cont (r : ℕ) {B : Type} [TopologicalSpace B] [UCompactlyGeneratedSpace.{0} B]
    {f : B → G.model.X.val.level n} (hf : Continuous f)
    (hm : ∀ x, f x ∈ Set.range (embed G r n)) :
    Continuous (fun x => retract G r n (f x)) :=
  G.subspace r n _ (hf.congr fun x => (embed_retract G r (hm x)).symm)

/- On a compact Hausdorff test space the graph of valid profiles is closed
by weak Hausdorffness of the decorated level. Its projection is a compact
surjection to a Hausdorff space, so continuity can be checked upstairs. -/
lemma valid_cont (r n : ℕ) {Z : Type} [TopologicalSpace Z] (f : I × stageAt G r n → Z)
    (test : ∀ (B : Type) [TopologicalSpace B] [CompactSpace B] [T2Space B]
      (u : B → I) (x : B → stageAt G r n) (z : B → T),
      Continuous u → Continuous x → Continuous z →
      (∀ b, Valid h G (embed G r n (x b)) (z b)) → Continuous (fun b => f (u b,x b))) :
    Continuous f := by
  have := ((G.F r).property.convenient n).1
  have := compactLeft I (stageAt G r n)
  apply continuous_from_uCompactlyGeneratedSpace.{0}
  intro B a
  let x (p : B × T) := embed G r n (a p.1).2
  have hx : Continuous x := (embed G r n).hom.continuous.comp
    (a.continuous.snd.comp continuous_fst)
  haveI : UCompactlyGeneratedSpace.{0} (B × T) := compactProdCG B T
  let E : Set (B × T) := {p | Valid h G (x p) p.2}
  have hc : IsClosed E :=
    ((Profile.decorated G.model.X).property.convenient n).2 (CompHaus.of (B × T))
      ⟨_,(label h G n).hom.continuous.comp hx⟩
      ⟨_,(smashQ L _).continuous.comp (mkPair continuous_snd hx)⟩
  letI : CompactSpace E := isCompact_iff_compactSpace.mp hc.isCompact
  let π : E → B := fun p => p.val.1
  have cp : Continuous π := continuous_subtype_val.fst
  have sp : Function.Surjective π := by
    intro b
    obtain ⟨z,hz,_⟩ := dataAt h G r (a b).2
    exact ⟨⟨(b,z),hz⟩,rfl⟩
  apply (cp.isClosedMap.isQuotientMap cp sp).continuous_iff.mpr
  exact test E _ _ _ (a.continuous.fst.comp cp) (a.continuous.snd.comp cp)
    continuous_subtype_val.snd (fun p => p.property)

namespace Strip
def hit (t : I) := Set.projIcc 0 1 zero_le_one (2*t.val)
def rest (u t : I) := Set.projIcc 0 1 zero_le_one (u.val-2*t.val)

lemma hit_val {u t : I} (a : 2*t.val ≤ u.val) : (hit t).val = 2*t.val := by
  let v : I := ⟨2*t.val,by constructor <;> linarith [t.property.1,u.property.2]⟩
  exact congrArg Subtype.val (Set.projIcc_val zero_le_one v)

lemma flow_zero (x : G.model.X.val.level n) : flow h G 0 n x = x := by
  unfold flow
  rw [motion_start]
  rfl

variable {G} {r : ℕ} {Z : BasedSpace.{0}}
variable (g : BasedMap (stageAt G (r+1) n) Z) (H : C(I × stageAt G r n,Z))
    (hs : ∀ x, H (0,x) = g (up G r n x)) (hb : ∀ t, H (t,(stageAt G r n).point) = Z.point)

def bottom (u : I) (x : stageAt G (r+1) n) :=
  g (retract G (r+1) n (flow h G u n (embed G (r+1) n x)))

def side (u : I) (x : stageAt G (r+1) n) (t : I) :=
  H (rest u t,retract G r n (flow h G (hit t) n (embed G (r+1) n x)))

/- Run the original map along the motion until the first edge is reached.
Then evaluate the given homotopy on the lower stage for the remaining time. -/
def fill (u : I) (x : stageAt G (r+1) n) (t : I) :=
  if u.val ≤ 2*t.val then bottom h g u x else side h H u x t

include hs in
lemma seam (u : I) (x : stageAt G (r+1) n) (z : T)
    (hz : Valid h G (embed G (r+1) n x) z) (a : 2*(z (r+1)).val ≤ u.val) :
    fill h g H u x (z (r+1)) = side h H u x (z (r+1)) := by
  unfold fill
  split
  · next b =>
    have eq := le_antisymm a b
    have hr : rest u (z (r+1)) = 0 := Set.projIcc_of_le_left _ (by linarith)
    have ht : hit (z (r+1)) = u := Subtype.ext ((hit_val a).trans eq)
    unfold side bottom
    rw [hr,ht,hs]
    apply congrArg g
    apply G.injective (r+1) n
    rw [embed_retract G _ (flow_mem h G _ x u),embed_up,
      embed_retract G _ (flow_down h G r x z hz u (by linarith))]
  · rfl

include hb in
lemma independent (u : I) (x : stageAt G (r+1) n) (z t : T)
    (hz : Valid h G (embed G (r+1) n x) z) (ht : Valid h G (embed G (r+1) n x) t) :
    fill h g H u x (z (r+1)) = fill h g H u x (t (r+1)) := by
  by_cases hx : embed G (r+1) n x = (G.model.X.val.level n).point
  · suffices ∀ v, fill h g H u x v = Z.point from (this _).trans (this _).symm
    intro v
    have hp (i : ℕ) : retract G i n (G.model.X.val.level n).point = (stageAt G i n).point :=
      (congrArg (retract G i n) (embed G i n).point_eq.symm).trans (retract_embed G i _)
    unfold fill bottom side
    rw [hx,(flow h G u n).point_eq,(flow h G (hit v) n).point_eq,hp,hp,hb,g.point_eq,ite_self]
  · rw [mark_inj hx (hz.symm.trans ht)]

include hs in
lemma fill_cont {B : Type} [TopologicalSpace B] [CompactSpace B] [T2Space B]
    (u : B → I) (x : B → stageAt G (r+1) n) (z : B → T)
    (hu : Continuous u) (hx : Continuous x) (hz : Continuous z)
    (hv : ∀ b, Valid h G (embed G (r+1) n (x b)) (z b)) :
    Continuous (fun b => fill h g H (u b) (x b) (z b (r+1))) := by
  let t := fun b => z b (r+1)
  have ct : Continuous t := (continuous_apply _).comp hz
  have cu := continuous_subtype_val.comp hu
  have cv : Continuous (fun b => 2*(t b).val) := continuous_const.mul (continuous_subtype_val.comp ct)
  let E := {b | 2*(t b).val ≤ (u b).val}
  have ce : IsClosed E := isClosed_le cv cu
  letI : CompactSpace E := isCompact_iff_compactSpace.mp ce.isCompact
  have cy := (embed G (r+1) n).hom.continuous.comp hx
  have cb : Continuous (fun b => bottom h g (u b) (x b)) :=
    g.hom.continuous.comp (retract_cont G (r+1) ((flow_cont h G n).comp (hu.prodMk cy))
      (fun b => flow_mem h G _ (x b) (u b)))
  have cs : Continuous (fun b : E => side h H (u b) (x b) (t b)) := by
    have ch : Continuous (fun b => hit (t b)) := by unfold hit; fun_prop
    have cr : Continuous (fun b => rest (u b) (t b)) := by unfold rest; fun_prop
    refine H.continuous.comp ((cr.comp continuous_subtype_val).prodMk (retract_cont G r
      (((flow_cont h G n).comp (ch.prodMk cy)).comp continuous_subtype_val) ?_))
    intro b
    apply flow_down h G r (x b) (z b) (hv b) (hit (t b))
    rw [hit_val (show 2*(t b).val ≤ (u b).val from b.property)]
    change (t b).val ≤ _
    linarith
  rw [← continuousOn_univ,show (Set.univ : Set B) = {b | (u b).val ≤ 2*(t b).val} ∪ E by
    ext b; exact iff_of_true (Set.mem_univ b) (le_total (u b).val (2*(t b).val))]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_le cu cv) ce
  · exact cb.continuousOn.congr fun b hb => ite_eq_left hb
  · apply continuousOn_iff_continuous_domRestrict.mpr
    exact cs.congr fun b => (seam h g H hs _ _ _ (hv b) b.property).symm
end Strip
open Strip

include h in
theorem allHEP (r n : ℕ) : StableConesSpec.hep (up G r n) := by
  intro Z _ g H hs hb
  let pick (x : stageAt G (r+1) n) := (dataAt h G (r+1) x).choose
  have hp (x : stageAt G (r+1) n) : Valid h G (embed G (r+1) n x) (pick x) :=
    (dataAt h G (r+1) x).choose_spec.1
  let f (p : I × stageAt G (r+1) n) := fill h g H p.1 p.2 (pick p.2 (r+1))
  have fc : Continuous f := by
    apply valid_cont h G (r+1) n f
    intro B _ _ _ u x z hu hx hz hv
    exact (fill_cont h g H hs u x z hu hx hz hv).congr fun b =>
      independent h g H hb (u b) (x b) (z b) _ (hv b) (hp _)
  refine ⟨⟨f,fc⟩,?_,?_⟩
  · intro x
    change fill h g H 0 x (pick x (r+1)) = g x
    unfold fill bottom
    rw [ite_eq_left (show (0:I).val ≤ 2*(pick x (r+1)).val from mul_nonneg (by norm_num) (pick x (r+1)).property.1),flow_zero,retract_embed]
  · intro u x
    obtain ⟨z,hz,hl,_⟩ := dataAt h G r x
    rw [← embed_up] at hz
    have e := hl (r+1) (Nat.lt_succ_self _)
    change fill h g H u (up G r n x) _ = _
    rw [independent h g H hb _ _ _ z (hp _) hz,seam h g H hs _ _ _ hz
      (by rw [e]; simpa using u.property.1)]
    have hr : rest u 0 = u := by
      unfold rest
      rw [show (0:I).val = 0 by rfl,mul_zero,sub_zero,Set.projIcc_val]
    have ht : hit 0 = 0 := Set.projIcc_of_le_left _ (by simp)
    unfold side
    rw [e,hr,ht,flow_zero,embed_up,retract_embed]

theorem filteredHEP (d : ∀ A B : Sp.{0}, Day A B (A ⊗ B))
    (s : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n)
    (h : Coherent d s) (A : Sp.{0}) [MonObj A] [IsCommMonObj A]
    (p : ℕ) (hp : p.Prime) (G : FilteredFree d s A (LocalizationSpec.away p hp)) (r n : ℕ) :
    StableConesSpec.hep ((G.step r).level n) :=
  allHEP h G r n

end IndexGeometry.TOP05.StrictBordismLocalization.Extension
