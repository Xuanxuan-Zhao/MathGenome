import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.EMSphereAssembly
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Linearize
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Convolution
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Shift
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Triangles
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs Topology TopologicalSpace
open JointGeometry.StableModels.SuspensionGeometry.Specs
open scoped unitInterval OnePoint MonoidalCategory
namespace IndexGeometry.TOP05.EMSphereAssembly
open OrthogonalSpec OrthogonalComparison ConvolutionSpec LinearizeSpec EMAssemblySpec SpaceBridge
open private smashQ smashBase intoK adj uncurryTime from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
open private smashSymmetry from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Shift
open private continuous_from_kification_id from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
open private suspension_preserves_stableEquivalence from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExcision
open private colimit_iso_of_interleaving stageComparison stageReturn stageComparison_return
  stageReturn_comparison shiftDiagram suspensionDiagram from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels_SuspensionStableComparison
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

structure BH (X Y : BasedSpace.{u}) where
  e : X ≃ₜ Y
  bp : e X.point = Y.point

namespace BH
variable {X Y Z : BasedSpace.{u}}
def inv (f : BH X Y) : BH Y X := ⟨f.e.symm,f.e.symm_apply_eq.mpr f.bp.symm⟩
def mul (f : BH X Y) (g : BH Y Z) : BH X Z :=
  ⟨f.e.trans g.e,(congrArg g.e f.bp).trans g.bp⟩
def map (f : BH X Y) : BasedMap X Y := ⟨⟨_,f.e.continuous⟩,f.bp⟩
def sus (f : BH X Y) : BH (suspension X) (suspension Y) := by
  let g := suspMap f.map
  let h := suspMap f.inv.map
  refine ⟨{ toFun := g
            invFun := h
            left_inv := ?_
            right_inv := ?_
            continuous_toFun := g.hom.continuous
            continuous_invFun := h.hom.continuous },g.point_eq⟩
  · exact fun z => Quot.inductionOn z fun p => congrArg (suspMk X p.1) (f.e.symm_apply_apply p.2)
  · exact fun z => Quot.inductionOn z fun p => congrArg (suspMk Y p.1) (f.e.apply_symm_apply p.2)

def swap (X Y : BasedSpace.{u}) : BH (smash X Y) (smash Y X) := ⟨smashSymmetry X Y,rfl⟩

def right (Z : BasedSpace.{u}) (hz : IsCGWH Z) (hx : IsCGWH X)
    (hy : IsCGWH Y) (f : BH (suspension X) Y) :
    BH (suspension (smash Z X)) (smash Z Y) := by
  let := hz.1
  let := hx.1
  let := hy.1
  let i := adj (BasedMap.id (smash Z Y))
  let a (t : I) : BasedMap X (mappingSpace Z (smash Z Y)) :=
    ⟨⟨fun x => i (f.e (suspMk X t x)),i.hom.continuous.comp
      (f.e.continuous.comp ((continuous_suspMk X).comp (continuous_const.prodMk continuous_id)))⟩,
      by change i (f.e (suspMk X t X.point)) = _
         rw [suspMk_eq_point (.inr (.inr rfl)), f.bp,i.point_eq]⟩
  let b (t : I) := adj.symm (a t)
  have cb : Continuous (fun p : I × smash Z X => b p.1 p.2) := by
    apply (uncurryTime b).mpr
    simp only [b,Equiv.apply_symm_apply]
    exact i.hom.continuous.comp (f.e.continuous.comp (continuous_suspMk X))
  let g : BasedMap (suspension (smash Z X)) (smash Z Y) :=
    suspDesc ⟨_,cb⟩ (by
      rintro ⟨t,w⟩ h
      change b t w = _
      obtain ⟨⟨z,x⟩,rfl⟩ := (smashQ Z X).surjective w
      rcases h with ht|ht|hw
      · exact smashBase (.inr ((congrArg f.e (suspMk_eq_point (.inl ht))).trans f.bp))
      · exact smashBase (.inr ((congrArg f.e (suspMk_eq_point (.inr (.inl ht)))).trans f.bp))
      · exact (congrArg (b t) hw).trans (b t).point_eq)
  let c (t : I) : BasedMap (smash Z X) (suspension (smash Z X)) :=
    ⟨⟨suspMk _ t,(continuous_suspMk _).comp (continuous_const.prodMk continuous_id)⟩,
      suspMk_eq_point (.inr (.inr rfl))⟩
  let d : BasedMap (suspension X) (mappingSpace Z (suspension (smash Z X))) :=
    suspDesc ⟨_,(uncurryTime c).mp (continuous_suspMk _)⟩ (by
      rintro ⟨t,x⟩ h
      apply BasedMap.ext
      intro z
      change suspMk _ t (smashPoint Z X z x) = (suspension _).point
      exact suspMk_eq_point (h.imp_right (Or.imp_right fun hx => smashBase (.inr hx))))
  let h := adj.symm (d.comp f.inv.map)
  refine ⟨{ toFun := g
            invFun := h
            left_inv := ?_
            right_inv := ?_
            continuous_toFun := g.hom.continuous
            continuous_invFun := h.hom.continuous },g.point_eq⟩
  · rintro ⟨t,w⟩
    obtain ⟨⟨z,x⟩,rfl⟩ := (smashQ Z X).surjective w
    exact congrArg (fun y => (show BasedMap Z _ from d y) z) (f.e.symm_apply_apply (suspMk X t x))
  · intro w
    obtain ⟨⟨z,y⟩,rfl⟩ := (smashQ Z Y).surjective w
    obtain ⟨⟨t,x⟩,rfl⟩ := f.e.surjective y
    change g ((show BasedMap Z _ from d (f.e.symm (f.e _))) z) = _
    rw [Homeomorph.symm_apply_apply]
    rfl
end BH

lemma stable_of_stage {E F : ConvenientSpectrum.{u}} (f : suspensionFunctor.obj E ⟶ F)
    (h : ∀ j n, ∃ i : (shiftDiagram E j).obj n ≅ (stablePiDiagram F.obj j).obj n,
      (stablePiNatTrans f.hom j).app n = stageComparison E j n ≫ i.hom ∧
      Epi (stageComparison E j n)) : convenientStableEquivalence f := by
  intro j
  choose i hi he using h j
  let a := stablePiNatTrans f.hom j
  let b := fun n => (i n).inv ≫ stageReturn E j n
  have hab (n : ℕ) : a.app n ≫ b n = (suspensionDiagram E j).map
      (homOfLE (Nat.le_add_right n 1)) := by
    unfold a b
    rw [hi, Category.assoc, Iso.hom_inv_id_assoc, stageComparison_return]
  have hba (n : ℕ) : b n ≫ a.app (n+1) = (stablePiDiagram F.obj j).map
      (homOfLE (Nat.le_add_right n 1)) := by
    have : Epi (a.app n) := by unfold a; rw [hi]; infer_instance
    apply (cancel_epi (a.app n)).mp
    rw [← Category.assoc, hab]
    exact a.naturality _
  obtain ⟨e,heq⟩ := colimit_iso_of_interleaving _ _ a.app b hab hba
  have he' : stablePiMap f.hom j = e.hom := by
    apply colimit.hom_ext
    intro n
    exact (ι_colimMap a n).trans (heq n).symm
  rw [he']
  infer_instance

variable (A : Type u) [AddCommGroup A]
section
variable {X Y Z : BasedSpace.{u}}
def lin (f : BH X Y) : BH (linear A X) (linear A Y) := by
  let g := Linearize.linearMap A (X := X) (Y := Y) f.e f.e.continuous f.bp
  let h := Linearize.linearMap A (X := Y) (Y := X) f.inv.e f.inv.e.continuous f.inv.bp
  exact ⟨{ toFun := g
           invFun := h
           left_inv := Linearize.push_cancel A (X := X) (Y := Y) f.e f.bp
           right_inv := Linearize.push_cancel A (X := Y) (Y := X) f.inv.e f.inv.bp
           continuous_toFun := g.hom.continuous
           continuous_invFun := h.hom.continuous }, g.point_eq⟩

lemma twice (f : X → Y) (g : Y → Z)
    (hf : f X.point = Y.point) (hg : g Y.point = Z.point) (v : SumAt A X.point) :
    push A Y.point Z.point g (push A X.point Y.point f v) =
      push A X.point Z.point (g ∘ f) v := by
  obtain ⟨w,rfl⟩ := Linearize.eval_surjective A X.point v
  rw [Linearize.push_eval A _ _ _ hf,Linearize.push_eval A _ _ _ hg,
    Linearize.push_eval A _ _ _ (show (g ∘ f) X.point = Z.point by simp [hf,hg])]
  rfl

def step (m : ℕ) : BH (suspension (S.{u} m)) (S (m+1)) :=
  ⟨Linearize.sphereHomeo m,(Linearize.sphereStep m).point_eq⟩

def reflCoord (X : BasedSpace.{u}) (n : ℕ) : BH (suspension X) (suspension X) :=
  let g := suspensionReflection X n
  let h := JointGeometry.StableModels.SuspensionGeometry.suspensionReflection_involutive X n
  ⟨{ toFun := g
     invFun := g
     left_inv := h
     right_inv := h
     continuous_toFun := g.hom.continuous
     continuous_invFun := g.hom.continuous }, g.point_eq⟩

def insert (f : BH (suspension X) Y) (t : I) (x : X) := f.e (suspMk X t x)
lemma insert_bp (f : BH (suspension X) Y) (t : I) : insert f t X.point = Y.point :=
  (congrArg f.e (suspMk_eq_point (.inr (.inr rfl)))).trans f.bp

def act (f : BH (suspension X) Y) (t : I) (v : linear A X) : linear A Y :=
  push A X.point Y.point (insert f t) v

lemma act_change (f : BH (suspension X) Y) (g : BH (suspension X) Z)
    (t : I) (v : linear A X) :
    (lin A (f.inv.mul g)).e (act A f t v) = act A g t v := by
  refine (twice A (X:=X) (Y:=Y) (Z:=Z) (insert f t) (f.inv.mul g).e
    (insert_bp f t) (f.inv.mul g).bp v).trans ?_
  apply congrArg (fun k => push A X.point Z.point k v)
  exact funext fun x => congrArg g.e (f.e.symm_apply_apply (suspMk X t x))

lemma epi_act (c : Construction A) {m : ℕ} (e : BH (S m) X)
    (f : BH (suspension X) Y)
    (a : BasedMap (suspension (linear A X)) (linear A Y))
    (ha : ∀ t v, a (suspMk _ t v) = act A f t v) (k : ℕ) :
    Function.Surjective (piMap a k) := by
  let B : Sp := ⟨HB A,c.coeff⟩
  let g := (step m).inv.mul (e.sus.mul f)
  have sq (t : I) (v : (HB A).level m) :
      a (suspMk _ t ((lin A e).e v)) =
      (lin A g).e ((restrict B).obj.structureMap m (suspMk _ t v)) := by
    rw [ha]
    exact (twice A (X:=S m) (Y:=X) (Z:=Y) e.e (insert f t) e.bp
      (insert_bp f t) v).trans (act_change A (step m) (e.sus.mul f) t v).symm
  intro y
  obtain ⟨x,hx⟩ := (Linearize.piPush A (X:=S (m+1)) (Y:=Y) g.e g.bp (k+2)).surjective y
  obtain ⟨hv,d,_,_,hd⟩ := Linearize.levels A c.coeff
  have lift : ∃ z : CubicalLoop (k+2) (suspension ((HB A).level m)),
      (⟦mapLoop ((restrict B).obj.structureMap m) z⟧ : Spaces.pi (k+2) _) = x := by
    by_cases h : k+2 = m+1
    · obtain rfl : m = k+1 := by omega
      obtain ⟨w,hw⟩ := (d (k+1)).surjective (d (k+2) x)
      obtain ⟨v,rfl⟩ := Quotient.mk_surjective w
      exact ⟨suspendLoop v,(d _).injective ((hd _ v).trans hw)⟩
    · exact ⟨default,@Subsingleton.elim _ (hv (m+1) (k+2) h) _ _⟩
  obtain ⟨z,rfl⟩ := lift
  refine ⟨⟦mapLoop (suspMap (lin A e).map) z⟧, ?_⟩
  refine Eq.trans ?_ hx
  apply congrArg Quotient.mk'
  apply GenLoop.ext
  intro p
  change a (suspMap (lin A e).map (z p)) = (lin A g).e ((restrict B).obj.structureMap m (z p))
  generalize z p = w
  obtain ⟨t,v⟩ := w
  exact sq t v
end

abbrev W (c : Construction A) (X : Spaces.Objects.{u}) : Sp := ⟨target A X,c.valid X⟩
abbrev U (X : Spaces.Objects.{u}) (n : ℕ) := smash (S n) X.val
def leftStep (X : Spaces.Objects.{u}) (n : ℕ) : BH (suspension (U X n)) (U X (n+1)) :=
  ((BH.swap (S n) X.val).sus.mul
    (BH.right X.val X.property (Convolution.sphere.property.convenient n)
      (Convolution.sphere.property.convenient (n+1)) (step n))).mul (BH.swap X.val (S (n+1)))

def coord (X : Spaces.Objects.{u}) (n : ℕ) : BH (suspension (U X n)) (U X (n+1)) :=
  (reflCoord _ n).mul (leftStep X n)

lemma coord_apply (c : Construction A) (X : Spaces.Objects.{u}) (n : ℕ) (t : I)
    (v : linear A (U X n)) :
    suspensionShiftLevel (restrict (W A c X)) n (suspMk _ t v) = act A (coord X n) t v := by
  change push A (U X n).point (U X (n+1)).point
    ((free 0 X).act (OrthogonalSpec.circle n (parityCoordinate n t))) v = _
  apply congrArg (fun k => push A (U X n).point (U X (n+1)).point k v)
  funext w
  obtain ⟨⟨z,x⟩,rfl⟩ := (smashQ (S n) X.val).surjective w
  rfl

variable {X Y : Spaces.Objects.{u}}
def rstep (f : BH (suspension X.val) Y.val) (n : ℕ) :
    BH (suspension (U X n)) (U Y n) :=
  BH.right (S n) (Convolution.sphere.property.convenient n) X.property Y.property f

def shiftMap (c : Construction A) (f : BH (suspension X.val) Y.val) (n : ℕ) :
    BasedMap (suspension (linear A (U X n))) (linear A (U Y n)) :=
  (lin A ((coord X n).inv.mul (rstep f n))).map.comp
    (suspensionShiftLevel (restrict (W A c X)) n)

lemma shift_apply (c : Construction A) (f : BH (suspension X.val) Y.val)
    (n : ℕ) (t : I) (v : linear A (U X n)) :
    shiftMap A c f n (suspMk _ t v) = act A (rstep f n) t v := by
  change (lin A ((coord X n).inv.mul (rstep f n))).e (suspensionShiftLevel (restrict (W A c X)) n (suspMk _ t v)) = _
  rw [coord_apply]
  exact act_change A _ _ _ _

def shift (c : Construction A) (f : BH (suspension X.val) Y.val) :
    suspensionFunctor.obj (restrict (W A c X)) ⟶ restrict (W A c Y) :=
  ObjectProperty.homMk {
    level := shiftMap A c f
    commute := by
      intro n t w
      induction w using Cofiber.susInd (linear A (U X n)) with | h s v =>
        let j := OrthogonalSpec.circle n t
        change shiftMap A c f (n+1) (suspMk _ s ((target A X).act j v)) =
          (target A Y).act j (shiftMap A c f n (suspMk _ s v))
        rw [shift_apply,shift_apply]
        refine (twice A (X:=U X n) (Y:=U X (n+1)) (Z:=U Y (n+1))
          ((free 0 X).act j) _ ((c.freeValid X).based j) (insert_bp _ s) v).trans ?_
        refine Eq.trans ?_ (twice A (X:=U X n) (Y:=U Y n) (Z:=U Y (n+1))
          _ ((free 0 Y).act j) (insert_bp _ s) ((c.freeValid Y).based j) v).symm
        apply congrArg (fun k => push A (U X n).point (U Y (n+1)).point k v)
        funext w
        obtain ⟨⟨z,x⟩,rfl⟩ := (smashQ (S n) X.val).surjective w
        rfl }

def piIso {V Z : BasedSpace.{u}} (e : BH V Z) (k : ℕ) :
    AddCommGrpCat.of (Additive (Spaces.pi (k+2) V)) ≅
    AddCommGrpCat.of (Additive (Spaces.pi (k+2) Z)) where
  hom := AddCommGrpCat.ofHom (piMap e.map k).toAdditive
  inv := AddCommGrpCat.ofHom (piMap e.inv.map k).toAdditive
  hom_inv_id := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    rintro ⟨v⟩
    apply congrArg Quotient.mk'
    exact GenLoop.ext _ _ fun t => e.e.symm_apply_apply (v t)
  inv_hom_id := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    rintro ⟨v⟩
    apply congrArg Quotient.mk'
    exact GenLoop.ext _ _ fun t => e.e.apply_symm_apply (v t)

def Round (X : Spaces.Objects.{u}) := ∀ n, ∃ m, Nonempty (BH (S m) (U X n))

lemma shift_stable (c : Construction A) (f : BH (suspension X.val) Y.val)
    (h : Round X) : convenientStableEquivalence (shift A c f) := by
  apply stable_of_stage
  intro j r
  let n := tailStart j + r
  let k := excessDegree j + r
  refine ⟨piIso (lin A ((coord X n).inv.mul (rstep f n))) k,?_,?_⟩
  · apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    rintro ⟨v⟩
    rfl
  · obtain ⟨m,⟨e⟩⟩ := h n
    apply (AddCommGrpCat.epi_iff_surjective _).mpr
    exact epi_act A c e (coord X n) _ (coord_apply A c X n) k

lemma round_next (f : BH (suspension X.val) Y.val) (h : Round X) : Round Y := by
  intro n
  obtain ⟨m,⟨e⟩⟩ := h n
  exact ⟨m+1,⟨((step m).inv.mul e.sus).mul (rstep f n)⟩⟩

def seqIso {E F : ConvenientSpectrum.{u}} (e : ∀ n, BH (E.obj.stage n) (F.obj.stage n))
    (h : ∀ n t x, (e (n+1)).e (E.obj.structureMap n (suspMk _ t x)) =
      F.obj.structureMap n (suspMk _ t ((e n).e x))) : E ≅ F where
  hom := ObjectProperty.homMk { level := fun n => (e n).map, commute := h }
  inv := ObjectProperty.homMk {
    level := fun n => (e n).inv.map
    commute := by
      intro n t y
      apply (e (n+1)).e.injective
      change (e (n+1)).e ((e (n+1)).e.symm _) =
        (e (n+1)).e (E.obj.structureMap n (suspMk _ t ((e n).e.symm y)))
      rw [Homeomorph.apply_symm_apply,h,Homeomorph.apply_symm_apply] }
  hom_inv_id := ObjectProperty.hom_ext _ (SpectrumMap.ext fun n x => (e n).e.symm_apply_apply x)
  inv_hom_id := ObjectProperty.hom_ext _ (SpectrumMap.ext fun n x => (e n).e.apply_symm_apply x)

variable {Q D R : Sp.{u}}
abbrev Free (X : Spaces.Objects.{u}) := Enriched.F X 0
def dayH (d : Day Q (Free X) D) (n : ℕ) : BH (smash (Q.val.level n) X.val) (D.val.level n) := by
  let e := (Convolution.tensor Q X).choose_spec D d
  exact ⟨e.choose n,(e.choose_spec n _ _).trans ((Convolution.pairing d).left n 0 _)⟩

lemma day_apply (d : Day Q (Free X) D) (n : ℕ) (y : Q.val.level n) (x : X.val) :
    (dayH d n).e (smashPoint _ _ y x) = d.p n 0 y (EnrichedSpec.gen 0 X x) :=
  ((Convolution.tensor Q X).choose_spec D d).choose_spec n y x

lemma day_act (d : Day Q (Free X) D) {m n : ℕ} (j : J m n) (y : Q.val.level m) (x : X.val) :
    (dayH d n).e (smashPoint _ _ (Q.val.act j y) x) =
      D.val.act j ((dayH d m).e (smashPoint _ _ y x)) := by
  rw [day_apply,day_apply]
  have w := (Convolution.pairing d).nat j (unit 0) y (EnrichedSpec.gen 0 X x)
  rw [(Free X).property.identity,Convolution.dsZero] at w
  exact w

def dayStep (d : Day Q (Free X) D) (b : Day Q (Free Y) R)
    (f : BH (suspension X.val) Y.val) (n : ℕ) :
    BH (suspension (D.val.level n)) (R.val.level n) :=
  ((dayH d n).inv.sus.mul (BH.right _ (Q.property.convenient n) X.property Y.property f)).mul
    (dayH b n)

lemma dayStep_apply (d : Day Q (Free X) D) (b : Day Q (Free Y) R)
    (f : BH (suspension X.val) Y.val) (n : ℕ) (t : I) (z : Q.val.level n) (x : X.val) :
    (dayStep d b f n).e (suspMk _ t ((dayH d n).e (smashPoint _ _ z x))) =
      (dayH b n).e (smashPoint _ _ z (insert f t x)) := by
  exact congrArg (fun w => (dayH b n).e
    ((BH.right _ (Q.property.convenient n) X.property Y.property f).e (suspMk _ t w)))
    ((dayH d n).e.symm_apply_apply (smashPoint _ _ z x))

lemma day_cases (d : Day Q (Free X) D) (n : ℕ) (v : D.val.level n) :
    ∃ z x, v = (dayH d n).e (smashPoint _ _ z x) := by
  obtain ⟨w,rfl⟩ := (dayH d n).e.surjective v
  obtain ⟨⟨z,x⟩,rfl⟩ := (smashQ (Q.val.level n) X.val).surjective w
  exact ⟨z,x,rfl⟩

def dayIso (d : Day Q (Free X) D) (b : Day Q (Free Y) R)
    (f : BH (suspension X.val) Y.val) :
    suspensionFunctor.obj (restrict D) ≅ restrict R :=
  seqIso (dayStep d b f) (by
    intro n t w
    induction w using Cofiber.susInd (D.val.level n) with | h s v =>
      obtain ⟨z,x,rfl⟩ := day_cases d n v
      let j := OrthogonalSpec.circle n t
      change (dayStep d b f (n+1)).e (suspMk _ s (D.val.act j _)) =
        R.val.act j ((dayStep d b f n).e (suspMk _ s _))
      rw [← day_act,dayStep_apply,dayStep_apply,day_act])

abbrev B (c : Construction A) : Sp := ⟨HB A,c.coeff⟩
variable (c : Construction A) (q : Q ⟶ B A c)

def asmMap (d : Day Q (Free X) D) : restrict D ⟶ restrict (W A c X) :=
  restriction.map (show D ⟶ W A c X from c.assembly Q q X D d)

lemma formula (d : Day Q (Free X) D) (n : ℕ) (y : Q.val.level n) (x : X.val) :
    (asmMap A c q d).hom.level n ((dayH d n).e (smashPoint _ _ y x)) =
      assemble A X n ((show Map Q (B A c) from q).level n y) x := by
  rw [day_apply]
  exact c.formula Q q X D d n y x

lemma square (d : Day Q (Free X) D) (b : Day Q (Free Y) R)
    (f : BH (suspension X.val) Y.val) :
    (dayIso d b f).hom ≫ asmMap A c q b =
      suspensionFunctor.map (asmMap A c q d) ≫ shift A c f := by
  apply ObjectProperty.hom_ext
  apply SpectrumMap.ext
  intro n w
  induction w using Cofiber.susInd (D.val.level n) with | h s v =>
    obtain ⟨z,x,rfl⟩ := day_cases d n v
    change (asmMap A c q b).hom.level n ((dayStep d b f n).e (suspMk _ s _)) =
      shiftMap A c f n (suspMk _ s ((asmMap A c q d).hom.level n _))
    rw [dayStep_apply,formula,formula,shift_apply]
    exact (twice A (X:=S n) (Y:=U X n) (Z:=U Y n)
      (fun a => smashPoint _ _ a x) (insert (rstep f n) s)
      (smashBase (.inl rfl)) (insert_bp _ s) _).symm

lemma next_stable (d : Day Q (Free X) D) (b : Day Q (Free Y) R)
    (f : BH (suspension X.val) Y.val) (h : Round X)
    (hd : convenientStableEquivalence (asmMap A c q d)) :
    convenientStableEquivalence (asmMap A c q b) := by
  have hs : convenientStableEquivalence (suspensionFunctor.map (asmMap A c q d)) :=
    suspension_preserves_stableEquivalence _ hd
  rw [(dayIso d b f).eq_inv_comp.mpr (square A c q d b f)]
  intro j
  let G := Sequential.stableGroupFunctor j
  change IsIso (G.map ((dayIso d b f).inv ≫ suspensionFunctor.map (asmMap A c q d) ≫ shift A c f))
  have : IsIso (G.map (suspensionFunctor.map (asmMap A c q d))) := hs j
  have : IsIso (G.map (shift A c f)) := shift_stable A c f h j
  rw [G.map_comp,G.map_comp]
  infer_instance
section TwoPoint
variable {X : Spaces.Objects.{u}} [DiscreteTopology X.val]
  (x : X.val) (hx : x ≠ X.val.point) (two : ∀ y : X.val, y = x ∨ y = X.val.point)

include hx two in
def twoPointSmash (Z : BasedSpace.{u}) (hZ : IsCGWH Z) :
    BH Z (smash Z X.val) := by
  classical
  let k : Z → X.val → Z := fun z y => if y = x then z else Z.point
  have hc : Continuous (fun p : Z × X.val => k p.1 p.2) := by
    have ho : IsClopen {p : Z × X.val | p.2 = x} :=
      (isClopen_discrete ({x} : Set X.val)).preimage continuous_snd
    unfold k
    refine Continuous.if (p := fun p : Z × X.val => p.2 = x) ?_ continuous_fst continuous_const
    intro p hp
    rw [ho.frontier_eq] at hp
    contradiction
  let r : BasedMap (smash Z X.val) Z := Convolution.smashDesc k
    (hc.comp (@continuous_from_kification_id.{u} (Z × X.val) _))
    (by intro y; simp [k]) (by intro z; simp [k,Ne.symm hx])
  let := hZ.1
  refine ⟨{ toFun := fun z => smashPoint _ _ z x
            invFun := r
            left_inv := ?_
            right_inv := ?_
            continuous_toFun := (smashQ Z X.val).continuous.comp
              (@intoK.{u} Z (Z × X.val) _ instTopologicalSpaceProd _ _
                (continuous_id.prodMk continuous_const))
            continuous_invFun := r.hom.continuous },smashBase (.inl rfl)⟩
  · intro z
    exact ite_eq_left rfl
  · intro b
    obtain ⟨⟨z,y⟩,rfl⟩ := (smashQ Z X.val).surjective b
    change smashPoint Z X.val (k z y) x = smashPoint Z X.val z y
    rcases two y with rfl|rfl
    · simp [k]
    · rw [show k z X.val.point = Z.point from ite_eq_right (Ne.symm hx),
        smashBase (.inl rfl),smashBase (.inr rfl)]
end TwoPoint

open private jzero from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Enriched

lemma zero_case (e : BH X.val (S 0)) (hq : orthWeak q) (d : Day Q (Free X) D) :
    Round X ∧ convenientStableEquivalence (asmMap A c q d) := by
  have : Finite (J 0 0) := Set.finite_univ_iff.mp (by
    apply (Set.finite_singleton (unit 0) |>.insert ∞).subset
    intro j _
    exact jzero j)
  letI : DiscreteTopology (S.{u} 0) := inferInstanceAs (DiscreteTopology (ULift.{u} (J 0 0)))
  letI : DiscreteTopology X.val := e.e.symm.discreteTopology
  let x := e.e.symm (ULift.up (unit 0))
  have hx : x ≠ X.val.point := by
    intro h
    have h' := (e.e.symm_apply_eq.mp h).trans e.bp
    change ULift.up.{u} (unit 0) = ULift.up ∞ at h'
    simp [unit] at h'
  have two (y : X.val) : y = x ∨ y = X.val.point := by
    rcases jzero (e.e y).down with h|h
    · exact Or.inr (e.e.injective ((ULift.ext h).trans e.bp.symm))
    · exact Or.inl (e.e.eq_symm_apply.mpr (ULift.ext h))
  let s (n : ℕ) : BH (S n) (U X n) :=
    twoPointSmash x hx two _ (Convolution.sphere.property.convenient n)
  refine ⟨fun n => ⟨n,⟨s n⟩⟩,?_⟩
  let i : restrict Q ≅ restrict D := seqIso
    (fun n => (twoPointSmash x hx two _ (Q.property.convenient n)).mul (dayH d n))
    (fun n t y => day_act d (OrthogonalSpec.circle n t) y x)
  let l : restrict (B A c) ≅ restrict (W A c X) := seqIso (fun n => lin A (s n)) (by
    intro n t v
    let j := OrthogonalSpec.circle n t
    exact (twice A (X:=S n) (Y:=S (n+1)) (Z:=U X (n+1))
      (Linearize.move j) (s (n+1)).e (Linearize.move_base j) (s (n+1)).bp v).trans
      (twice A (X:=S n) (Y:=U X n) (Z:=U X (n+1)) (s n).e ((free 0 X).act j)
        (s n).bp ((c.freeValid X).based j) v).symm)
  have sq : i.hom ≫ asmMap A c q d = restriction.map q ≫ l.hom :=
    ObjectProperty.hom_ext _ (SpectrumMap.ext fun n y => formula A c q d n y x)
  rw [i.eq_inv_comp.mpr sq]
  intro j
  let G := Sequential.stableGroupFunctor j
  change IsIso (G.map (i.inv ≫ restriction.map q ≫ l.hom))
  have : IsIso (G.map (restriction.map q)) := hq j
  rw [G.map_comp,G.map_comp]
  infer_instance

lemma all_days (hq : orthWeak q) (n : ℕ) (e : BH X.val (S n)) (d : Day Q (Free X) D) :
    Round X ∧ convenientStableEquivalence (asmMap A c q d) := by
  induction n generalizing X D with
  | zero => exact zero_case A c q e hq d
  | succ n ih =>
    let Z : Spaces.Objects.{u} := ⟨S n,Convolution.sphere.property.convenient n⟩
    let f : BH (suspension Z.val) X.val := (step n).mul e.inv
    let b := Convolution.canonical Q (Free Z)
    obtain ⟨hr,hs⟩ := ih (X:=Z) ⟨Homeomorph.refl _,rfl⟩ b
    exact ⟨round_next f hr,next_stable A c q b d f hr hs⟩

theorem spheres : EMSphereAssemblySpec.spheres.{u} := by
  intro A inst c P
  letI := P.model
  letI := P.strict
  intro Q q _ hq n X e he
  exact (all_days A c q hq n (X:=ExactSpec.space X) ⟨e,he⟩
    (P.d Q (Free (ExactSpec.space X)))).2

end IndexGeometry.TOP05.EMSphereAssembly
