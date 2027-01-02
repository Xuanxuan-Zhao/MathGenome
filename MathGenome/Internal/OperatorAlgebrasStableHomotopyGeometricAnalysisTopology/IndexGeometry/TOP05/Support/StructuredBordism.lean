import Batteries.Tactic.OpenPrivate
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Algebra.Category.Grp.FilteredColimits
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomRing
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Convolution
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Localization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.StructuredBordism
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.IntegralBordism
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.StrictBordismLocalization

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open scoped TensorProduct unitInterval
namespace IndexGeometry.TOP05.StructuredBordism
open StructuredBordismSpec IndexGeometry.TOP05.Sequential
open IntegralBordism (cancelTransport transport_inj shiftAcross BasedProducts middleBased thomBased pairCont)
open IntegralBordism.MappingPath (evenRepresentatives push pushClass pushEval)
open private intoK from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {X Y : Levels} {E F : StructuredBordismSpec.Seq}

/-- A strict comparison of even block products preserves their induced
stable multiplications, independently of any odd level formula. -/
theorem compatible {m : Products X} {n : Products Y}
    {h : ∀ r, E.obj.stage (2*r) = X r} {k : ∀ r, F.obj.stage (2*r) = Y r}
    {P : PiMul E} {Q : PiMul F} (hp : Induced h m P) (hq : Induced k n Q)
    (f : E ⟶ F) (hf : OnProducts m n (evenMap h k f)) : Compatible P Q f := by
  intro i j x y
  obtain ⟨a,r,e,u,rfl⟩ := hp.1 i x
  obtain ⟨b,t,g,v,rfl⟩ := hp.1 j y
  obtain ⟨l,s,w,c,hc,ec⟩ := hp.2 i j a b r t e g u v
  obtain ⟨l',s',w',c',hc',ec'⟩ := hq.2 i j a b r t e g (push f u) (push f v)
  have hl : l' = l := Nat.add_left_cancel (s'.trans s.symm)
  subst l'
  rw [← hc, pushClass, pushClass, pushClass, ← hc']
  apply congrArg (@cls F (i+j) l)
  apply GenLoop.ext
  intro z
  apply transport_inj ((congrArg F.obj.stage s).trans (k (r+t)))
  change eval k s (push f c) z = eval k s c' z
  rw [pushEval f h k,ec,ec',hf]
  rw [pushEval f h k, pushEval f h k]

section DegreeTelescope
open TriangleSpec LocalizationSpec
variable [Preadditive TelescopeSpec.H.{0}]

/-- Transfer the telescope calculation along the natural stable group
comparison, retaining the specified numerator map on every class. -/
theorem localizes {D : Seq} (p : ℕ) (hp : p.Prime) (loc : LocalizationSpec.result.{0})
    (f : D ⟶ E) (g : D ⟶ F) (i : L.obj E ⟶ L.obj F)
    (fac : L.map f ≫ i = L.map g) (inv : Inverts (away p hp) i) :
    Localizes (away p hp) f g := by
  obtain ⟨hb,hg,_⟩ := loc.2.2 p hp
  refine ⟨⟨i,fac,inv,hb.2 i inv⟩,?_⟩
  intro j
  obtain ⟨P,⟨α⟩,hp',_⟩ := hg j
  obtain ⟨e,he⟩ := hp' i inv
  let a := (α.app E).symm.addCommGroupIsoToAddEquiv
  let b := (α.app F).addCommGroupIsoToAddEquiv
  let t := TensorProduct.congr a.toIntLinearEquiv (LinearEquiv.refl ℤ (Localization (away p hp)))
  refine ⟨t.toAddEquiv.trans (e.trans b),?_⟩
  intro x
  change b (e (a ((stableGroupFunctor j).map f x) ⊗ₜ[ℤ] 1)) = _
  rw [he]
  change α.hom.app F (P.map i (α.inv.app E ((stableGroupFunctor j).map f x))) = _
  rw [← ConcreteCategory.comp_apply, α.inv.naturality, ConcreteCategory.comp_apply]
  change α.hom.app F (P.map i (P.map (L.map f) (α.inv.app D x))) = _
  rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, fac]
  change α.hom.app F ((L ⋙ P).map g (α.inv.app D x)) = _
  rw [← ConcreteCategory.comp_apply, α.hom.naturality,
    ← ConcreteCategory.comp_apply, ← Category.assoc, α.inv_hom_id_app, Category.id_comp]

open TelescopeSpec
open Triangles (P πfac)

abbrev groupMap {A B : AddCommGrpCat.{0}} (f : A ⟶ B) : A →ₗ[ℤ] B :=
  f.hom.toIntLinearMap

def OnGroups (S : Submonoid ℤ) (g : E ⟶ F) : Prop :=
  ∀ j, IsLocalizedModule S (groupMap ((stableGroupFunctor j).map g))

omit [Preadditive TelescopeSpec.H.{0}] in
lemma ofIsoSquare {A B C D : AddCommGrpCat.{0}} (S : Submonoid ℤ)
    (a : A ≅ C) (b : B ≅ D) (f : A ⟶ B) (g : C ⟶ D)
    (h : f ≫ b.hom = a.hom ≫ g) (hg : IsLocalizedModule S (groupMap g)) :
    IsLocalizedModule S (groupMap f) := by
  apply (IsLocalizedModule.comp_iff_of_bijective_left S (groupMap b.hom)
    ((ConcreteCategory.isIso_iff_bijective b.hom).mp (by infer_instance))).mp
  change IsLocalizedModule S (groupMap (f ≫ b.hom))
  rw [h]
  exact (IsLocalizedModule.comp_iff_of_bijective_right S (groupMap a.hom)
    ((ConcreteCategory.isIso_iff_bijective a.hom).mp (by infer_instance))).mpr hg

theorem invertedOfGroups {A B : H.{0}} {S : Submonoid ℤ} (hz : (0 : ℤ) ∉ S)
    (hs : (-1 : ℤ) ∈ S) (i : A ⟶ B)
    (hi : ∀ j, IsLocalizedModule S (groupMap ((P j).map i))) : Inverts S i := by
  have localB : Local S B := by
    apply DegreeLocalization.detectLocal S P (fun j => ⟨πfac j⟩)
    intro j n hn
    have h := (Module.End.isUnit_iff _).mp ((hi j).map_units ⟨n,hn⟩)
    change Function.Bijective (fun x : (P j).obj B => (n : ℤ) • x) at h
    simpa only [natCast_zsmul] using h
  obtain ⟨_,_,c,hc,e,rfl⟩ := (DegreeLocalization.basicResult hz).1 A
  have hu := DegreeLocalization.universal hz
    (show Inverts S (c.ι.app ⟨0⟩) from ⟨c,hc,Iso.refl _,Category.comp_id _⟩)
  obtain ⟨b,hb⟩ := (hu.2 B localB).2 i
  change c.ι.app ⟨0⟩ ≫ b = i at hb
  suffices IsIso b from ⟨c,hc,asIso b,hb⟩
  apply Telescope.detect
  intro j
  obtain ⟨a,ha⟩ := DegreeLocalization.represent.{0} j
  let U := DegreeLocalization.sphere.{0} j
  have hu' : CompactSpec.Compact U := Compactness.sphereCompact ⟨_,j,rfl,⟨Iso.refl _⟩⟩
  let f := (Preadditive.rightComp U (c.ι.app ⟨0⟩)).toIntLinearMap
  let k := (Preadditive.rightComp U b).toIntLinearMap
  let hf : IsLocalizedModule S f := DegreeLocalization.localized hc hu' hz hs
  let hk : IsLocalizedModule S (k ∘ₗ f) := by
    apply (IsLocalizedModule.comp_iff_of_bijective_left S (a B).toIntLinearEquiv.toLinearMap
      (a B).bijective).mp
    have eq : (a B).toIntLinearEquiv.toLinearMap ∘ₗ k ∘ₗ f =
        groupMap ((P j).map i) ∘ₗ (a A).toIntLinearEquiv.toLinearMap := by
      apply LinearMap.ext
      intro x
      change a B ((x ≫ c.ι.app ⟨0⟩) ≫ b) = (P j).map i (a A x)
      rw [Category.assoc,hb,ha]
      rfl
    rw [eq]
    exact (IsLocalizedModule.comp_iff_of_bijective_right S (a A).toIntLinearEquiv.toLinearMap
      (a A).bijective).mpr (hi j)
  have bk : Function.Bijective k := by
    rw [← IsLocalizedModule.linearEquiv_of_isLocalizedModule_comp S f k]
    exact (IsLocalizedModule.linearEquiv S f (k ∘ₗ f)).bijective
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have eq : (fun x => (P j).map b x) = a B ∘ k ∘ (a c.pt).symm := by
    funext x
    change (P j).map b x = a B ((a c.pt).symm x ≫ b)
    rw [ha,AddEquiv.apply_symm_apply]
    rfl
  change Function.Bijective (fun x => (P j).map b x)
  rw [eq]
  exact (a B).bijective.comp (bk.comp (a c.pt).symm.bijective)

theorem roofLocalizes {D : Seq} (p : ℕ) (hp : p.Prime)
    {f : D ⟶ E} {g : D ⟶ F} (hf : stableEquivalences f) (hg : OnGroups (away p hp) g) :
    Localizes (away p hp) f g := by
  have : IsIso (L.map f) := convenientStableEquivalence.Q_inverts _ hf
  let i := inv (L.map f) ≫ L.map g
  have fac : L.map f ≫ i = L.map g := by unfold i; simp
  apply localizes p hp DegreeLocalization.result f g i fac
  apply invertedOfGroups (S := away p hp) (fun h => h (dvd_zero _)) (fun h =>
    (Nat.prime_iff_prime_int.mp hp).not_dvd_one (by simpa using h))
  intro j
  apply (IsLocalizedModule.comp_iff_of_bijective_right (away p hp) (groupMap ((P j).map (L.map f)))
    ((ConcreteCategory.isIso_iff_bijective ((P j).map (L.map f))).mp (by infer_instance))).mp
  change IsLocalizedModule _ (groupMap ((P j).map (L.map f) ≫ (P j).map i))
  rw [← CategoryTheory.Functor.map_comp,fac]
  exact ofIsoSquare _ ((πfac j).app D) ((πfac j).app F) _ _ ((πfac j).hom.naturality g) (hg j)

end DegreeTelescope

lemma transportPoint {A B : BasedSpace.{0}} (h : A = B) :
    transport h A.point = B.point := by cases h; rfl

lemma transportContinuous {A B : BasedSpace.{0}} (h : A = B) :
    Continuous (transport h) := by cases h; exact continuous_id

open MonoidalCategory
theorem orthBased [MonoidalCategory ConvolutionSpec.Sp.{0}]
    (d : ∀ A B : ConvolutionSpec.Sp.{0}, ConvolutionSpec.Day A B (A ⊗ B))
    (R : ConvolutionSpec.Sp.{0}) [MonObj R] : BasedProducts (orthMul d R) := by
  let q := Convolution.postPair (Convolution.pairing (d R R))
    (show OrthogonalSpec.Map _ _ from MonObj.mul (X := R))
  constructor
  · intro r s
    exact (transportContinuous _).comp (q.cont (2*r) (2*s))
  · intro r s y
    exact (congrArg (transport (congrArg R.val.level (Nat.mul_add 2 r s).symm))
      (q.left (2*r) (2*s) y)).trans (transportPoint _)
  · intro r s x
    exact (congrArg (transport (congrArg R.val.level (Nat.mul_add 2 r s).symm))
      (q.right (2*r) (2*s) x)).trans (transportPoint _)

variable {m : Products X} {i j : ℤ} {n k r t l : ℕ}

lemma outputIndex (e : tailStart i + n = 2*r) (f : tailStart j + k = 2*t) :
    ∃ l, tailStart (i+j) + l = 2*(r+t) ∧ degree (i+j) l = degree i n + degree j k := by
  refine ⟨2*(r+t) - tailStart (i+j),?_⟩
  unfold degree excessDegree
  unfold tailStart at *
  omega

def front {a b c : ℕ} (v : c = a + b) (x : Fin a) : Fin c :=
  (finCongr v).symm (Fin.castAdd b x)
def back {a b c : ℕ} (v : c = a + b) (y : Fin b) : Fin c :=
  (finCongr v).symm (Fin.natAdd a y)

lemma cover {a b c : ℕ} (v : c = a + b) (x : Fin c) :
    (∃ i, x = front v i) ∨ ∃ j, x = back v j := by
  subst c
  exact Fin.addCases (fun i => Or.inl ⟨i,rfl⟩) (fun j => Or.inr ⟨j,rfl⟩) x

variable (h : ∀ r, E.obj.stage (2*r) = X r) (hm : BasedProducts m)
  (e : tailStart i + n = 2*r) (f : tailStart j + k = 2*t)
  (u : tailStart (i+j) + l = 2*(r+t)) (v : degree (i+j) l = degree i n + degree j k)

lemma evalBoundary (a : Loop E i n) w (hw : w ∈ Cube.boundary (Fin (degree i n))) :
    eval h e a w = (X r).point := by
  unfold StructuredBordismSpec.eval
  rw [GenLoop.boundary a w hw,transportPoint]

lemma evalCont (a : Loop E i n) : Continuous (eval h e a) :=
  (transportContinuous _).comp a.1.continuous

def blockLoop (a : Loop E i n) (b : Loop E j k) : Loop E (i+j) l :=
  let p := ((congrArg E.obj.stage u).trans (h (r+t))).symm
  ⟨⟨fun w => transport p (m r t (eval h e a (w ∘ front v)) (eval h f b (w ∘ back v))),
    (transportContinuous p).comp (pairCont hm
      ((evalCont h e a).comp (continuous_pi fun z => continuous_apply (front v z)))
      ((evalCont h f b).comp (continuous_pi fun z => continuous_apply (back v z))))⟩,
    fun w hw => by
      change transport p (m r t (eval h e a (w ∘ front v)) (eval h f b (w ∘ back v))) = _
      obtain ⟨z,hz⟩ := hw
      rcases cover v z with ⟨x,rfl⟩|⟨y,rfl⟩
      · rw [evalBoundary h e a _ ⟨x,hz⟩,hm.left,transportPoint]
      · rw [evalBoundary h f b _ ⟨y,hz⟩,hm.right,transportPoint]⟩

lemma blockEval (a : Loop E i n) (b : Loop E j k) w :
    eval h u (blockLoop h hm e f u v a b) w =
      m r t (eval h e a (w ∘ front v)) (eval h f b (w ∘ back v)) :=
  cancelTransport ((congrArg E.obj.stage u).trans (h (r+t))) _

lemma inducedBlock {P : PiMul E} (hp : Induced h m P)
    (a : Loop E i n) (b : Loop E j k) :
    @cls E (i+j) l (blockLoop h hm e f u v a b) = P i j (cls a) (cls b) := by
  obtain ⟨l',u',v',c,hc,hc'⟩ := hp.2 i j n k r t e f a b
  have he : l' = l := Nat.add_left_cancel (u'.trans u.symm)
  subst l'
  rw [← hc]
  apply congrArg (@cls E (i+j) l)
  apply GenLoop.ext
  intro w
  apply transport_inj ((congrArg E.obj.stage u).trans (h (r+t)))
  exact (blockEval h hm e f u v a b w).trans (hc' w).symm

theorem inducedOfBlock (P : PiMul E)
    (hp : ∀ (i j : ℤ) (n k r t l : ℕ) (e : tailStart i + n = 2*r)
      (f : tailStart j + k = 2*t) (u : tailStart (i+j) + l = 2*(r+t))
      (v : degree (i+j) l = degree i n + degree j k) (a : Loop E i n) (b : Loop E j k),
      cls (blockLoop h hm e f u v a b) = P i j (cls a) (cls b)) : Induced h m P := by
  refine ⟨evenRepresentatives,?_⟩
  intro i j n k r t e f a b
  obtain ⟨l,u,v⟩ := outputIndex e f
  exact ⟨l,u,v,blockLoop h hm e f u v a b,hp i j n k r t l e f u v a b,
    blockEval h hm e f u v a b⟩

theorem pushBlock {m' : Products Y} (k' : ∀ r, F.obj.stage (2*r) = Y r)
    (hm' : BasedProducts m') (g : E ⟶ F) (hg : OnProducts m m' (evenMap h k' g))
    (a : Loop E i n) (b : Loop E j k) :
    push g (blockLoop h hm e f u v a b) =
      blockLoop k' hm' e f u v (push g a) (push g b) := by
  apply GenLoop.ext
  intro w
  apply transport_inj ((congrArg F.obj.stage u).trans (k' (r+t)))
  change eval k' u (push g (blockLoop h hm e f u v a b)) w =
    eval k' u (blockLoop k' hm' e f u v (push g a) (push g b)) w
  rw [pushEval g h k',blockEval,blockEval,hg,pushEval g h k',pushEval g h k']

def pullMul (a : ∀ i, G E i ≃+ G F i) (P : PiMul F) : PiMul E := fun i j =>
  { toFun := fun x => (a (i+j)).symm.toAddMonoidHom.comp
      ((P i j (a i x)).comp (a j).toAddMonoidHom)
    map_zero' := by
      ext y
      change (a (i+j)).symm ((P i j (a i 0)) (a j y)) = 0
      rw [map_zero,map_zero,AddMonoidHom.zero_apply,map_zero]
    map_add' := by
      intro x z
      ext y
      change (a (i+j)).symm ((P i j (a i (x+z))) (a j y)) =
        (a (i+j)).symm ((P i j (a i x)) (a j y)) + (a (i+j)).symm ((P i j (a i z)) (a j y))
      rw [map_add,map_add,AddMonoidHom.add_apply,map_add] }

include hm in
/-- Transfer along a stable equivalence, with control on every even
representative. No separate semistability hypothesis on E is needed. -/
theorem transferInduced {m' : Products Y} (k' : ∀ r, F.obj.stage (2*r) = Y r)
    (hm' : BasedProducts m') (g : E ⟶ F) (he : stableEquivalences g)
    (hg : OnProducts m m' (evenMap h k' g)) {P : PiMul F} (hp : Induced k' m' P) :
    ∃ Q, Induced h m Q ∧ Compatible Q P g := by
  have hi (j : ℤ) : IsIso ((stableGroupFunctor j).map g) := he j
  let a (j : ℤ) : G E j ≃+ G F j :=
    (asIso ((stableGroupFunctor j).map g)).addCommGroupIsoToAddEquiv
  let Q := pullMul a P
  have hQ : Compatible Q P g := fun i j x y =>
    (a (i+j)).apply_symm_apply (P i j (a i x) (a j y))
  refine ⟨Q,inducedOfBlock h hm Q ?_,hQ⟩
  intro i j n k r t l e f u v x y
  apply (ConcreteCategory.isIso_iff_bijective ((stableGroupFunctor (i+j)).map g)).mp (hi (i+j)) |>.1
  rw [hQ,pushClass,pushClass,pushClass,pushBlock h hm e f u v k' hm' g hg]
  exact inducedBlock k' hm' e f u v hp _ _

theorem middleInduced (T : Thom) (B : Middle) (g : B.E ⟶ T.E)
    (hg : first B T g) {P : PiMul T.E}
    (hp : Induced (X := T.A.level) (fun r => (T.stages r).1) T.R.mul P) :
    ∃ Q, Induced (X := B.X) (fun r => (B.stages r).1) B.mul Q ∧ Compatible Q P g :=
  transferInduced (fun r => (B.stages r).1) (middleBased B)
    (fun r => (T.stages r).1) (thomBased T) g hg.1 hg.2.1 hp

lemma blockHomotopic {a a' : Loop E i n} {b b' : Loop E j k}
    (ha : GenLoop.Homotopic a a') (hb : GenLoop.Homotopic b b') :
    GenLoop.Homotopic (blockLoop h hm e f u v a b) (blockLoop h hm e f u v a' b') := by
  obtain ⟨p⟩ := StableModel.Cubes.pathIff.mp ha
  obtain ⟨q⟩ := StableModel.Cubes.pathIff.mp hb
  apply StableModel.Cubes.pathIff.mpr
  refine ⟨{ toFun := fun s => blockLoop h hm e f u v (p s) (q s)
            source' := by rw [p.source,q.source]
            target' := by rw [p.target,q.target]
            continuous_toFun := ?_ }⟩
  apply StableModel.Cubes.cubesCont
  exact (transportContinuous ((congrArg E.obj.stage u).trans (h (r+t))).symm).comp
    (pairCont hm
      ((transportContinuous ((congrArg E.obj.stage e).trans (h r))).comp
        (StableModel.Cubes.evalCont (p.continuous.comp continuous_fst)
          (continuous_pi fun z => (continuous_apply (front v z)).comp continuous_snd)))
      ((transportContinuous ((congrArg E.obj.stage f).trans (h t))).comp
        (StableModel.Cubes.evalCont (q.continuous.comp continuous_fst)
          (continuous_pi fun z => (continuous_apply (back v z)).comp continuous_snd))))

lemma updateSame {a c : ℕ} (g : Fin a → Fin c) (hg : Function.Injective g)
    (w : Fin c → I) (x : Fin a) (s : I) :
    Function.update w (g x) s ∘ g = Function.update (w ∘ g) x s := by
  funext z
  simp [Function.update_apply,hg.eq_iff]

lemma updateOther {a c : ℕ} (g : Fin a → Fin c) {x : Fin c} (hg : ∀ z, g z ≠ x)
    (w : Fin c → I) (s : I) : Function.update w x s ∘ g = w ∘ g := by
  funext z
  simp [hg]

lemma frontInj {a b c : ℕ} (v : c = a + b) : Function.Injective (front v) := by
  intro x y h
  exact Fin.ext (congrArg (@Fin.val c) h)

lemma backInj {a b c : ℕ} (v : c = a + b) : Function.Injective (back v) := by
  intro x y h
  exact Fin.ext (Nat.add_left_cancel (show a + x.val = a + y.val from congrArg Fin.val h))

lemma frontNeBack {a b c : ℕ} (v : c = a + b) (x : Fin a) (y : Fin b) :
    front v x ≠ back v y := by
  intro h
  have : x.val = a + y.val := congrArg Fin.val h
  omega

lemma blockTransLeft (a a' : Loop E i n) (b : Loop E j k) (x : Fin (degree i n)) :
    blockLoop h hm e f u v (GenLoop.transAt x a a') b =
      GenLoop.transAt (front v x) (blockLoop h hm e f u v a b)
        (blockLoop h hm e f u v a' b) := by
  apply GenLoop.ext
  intro w
  simp only [blockLoop,GenLoop.transAt,GenLoop.coe_copy,GenLoop.mk_apply,
    StructuredBordismSpec.eval,ContinuousMap.coe_mk,Function.comp_apply,
    updateSame _ (frontInj v),updateOther (back v) (fun y => (frontNeBack v x y).symm)]
  split <;> rfl

lemma blockTransRight (a : Loop E i n) (b b' : Loop E j k) (x : Fin (degree j k)) :
    blockLoop h hm e f u v a (GenLoop.transAt x b b') =
      GenLoop.transAt (back v x) (blockLoop h hm e f u v a b)
        (blockLoop h hm e f u v a b') := by
  apply GenLoop.ext
  intro w
  simp only [blockLoop,GenLoop.transAt,GenLoop.coe_copy,GenLoop.mk_apply,
    StructuredBordismSpec.eval,ContinuousMap.coe_mk,Function.comp_apply,
    updateSame _ (backInj v),updateOther (front v) (fun y => frontNeBack v y x)]
  split <;> rfl

open StableModel.Cubes (advance cl clNext)

def twice (a : Loop E i n) : Loop E i (n+2) :=
  advance E.obj (tailStart i + n + 1) (advance E.obj (tailStart i + n) a)

lemma nextIndex (e : tailStart i + n = 2*r) :
    tailStart i + (n+2) = 2*(r+1) := by omega

abbrev stageClass (a : Loop E i n) : (stablePiDiagram E.obj i).obj n :=
  cl (E := E.obj) (j := i) (m := n) a

lemma twiceClass (a : Loop E i n) :
    (stablePiDiagram E.obj i).map (homOfLE (Nat.le_add_right n 2)) (stageClass a) =
      stageClass (twice a) := by
  let s : n ⟶ n+1 := homOfLE (Nat.le_succ n)
  let t : n+1 ⟶ n+2 := homOfLE (Nat.le_succ (n+1))
  rw [Subsingleton.elim (homOfLE (Nat.le_add_right n 2)) (s ≫ t),
    CategoryTheory.Functor.map_comp,ConcreteCategory.comp_apply]
  unfold s t stageClass twice
  rw [clNext,clNext]
  rfl

lemma stageSum (a b : Loop E i n) (x : Fin (degree i n)) :
    stageClass (GenLoop.transAt x b a) = stageClass a + stageClass b :=
  (HomotopyGroup.mul_spec (i := x) (p := a) (q := b)).symm

lemma stableSum (a b : Loop E i n) (x : Fin (degree i n)) :
    cls (GenLoop.transAt x b a) = cls a + cls b := by
  change colimit.ι (stablePiDiagram E.obj i) n (stageClass (GenLoop.transAt x b a)) = _
  rw [stageSum,map_add]
  rfl

section Descent
variable {D : Type}
  (φ : ∀ n r, tailStart i + n = 2*r → Loop E i n → D)
  (step : ∀ n r (e : tailStart i + n = 2*r) (a : Loop E i n),
    φ (n+2) (r+1) (nextIndex e) (twice a) = φ n r e a)

include step in
lemma raiseEven (a : Loop E i n) {N R : ℕ} (s : n ⟶ N)
    (z : tailStart i + N = 2*R) (e : tailStart i + n = 2*r) :
    ∃ b : Loop E i N, (stablePiDiagram E.obj i).map s (stageClass a) = stageClass b ∧
      φ N R z b = φ n r e a := by
  have hnr : n ≤ N := leOfHom s
  have hr : r ≤ R := by omega
  induction R, hr using Nat.le_induction generalizing N with
  | base =>
    have : N = n := by omega
    subst N
    exact ⟨a,by rw [Subsingleton.elim s (𝟙 _),CategoryTheory.Functor.map_id]; rfl,rfl⟩
  | succ R hR ih =>
    have hn : N = (2*R - tailStart i) + 2 := by omega
    subst N
    let m := 2*R - tailStart i
    have ht : n ≤ m := by unfold m; omega
    have hz : tailStart i + m = 2*R := by unfold m; omega
    obtain ⟨b,hb,eq⟩ := ih (homOfLE ht) hz ht
    refine ⟨twice b,?_,(step _ _ hz b).trans eq⟩
    rw [Subsingleton.elim s (homOfLE ht ≫ homOfLE (show m ≤ m+2 by omega)),
      CategoryTheory.Functor.map_comp,ConcreteCategory.comp_apply,hb,twiceClass]

variable [AddCommGroup D]
include step in
theorem descendEven
    (hom : ∀ n r (e : tailStart i + n = 2*r) (a b : Loop E i n),
      GenLoop.Homotopic a b → φ n r e a = φ n r e b)
    (add : ∀ n r (e : tailStart i + n = 2*r) (a b : Loop E i n),
      φ n r e (GenLoop.transAt 0 b a) = φ n r e a + φ n r e b) :
    ∃ ψ : G E i →+ D, ∀ n r (e : tailStart i + n = 2*r) (a : Loop E i n),
      ψ (cls a) = φ n r e a := by
  let A := stablePiDiagram E.obj i
  have agree {n k r t : ℕ} (e : tailStart i + n = 2*r) (f : tailStart i + k = 2*t)
      (a : Loop E i n) (b : Loop E i k) (eq : cls a = cls b) :
      φ n r e a = φ k t f b := by
    obtain ⟨l,s,w,eq'⟩ := Concrete.colimit_exists_of_rep_eq A (stageClass a) (stageClass b) eq
    let R := tailStart i + l
    let N := l + R
    let z : l ⟶ N := homOfLE (Nat.le_add_right _ _)
    have hv : tailStart i + N = 2*R := by unfold N R; omega
    obtain ⟨a',ha,ea⟩ := raiseEven φ step a (s ≫ z) hv e
    obtain ⟨b',hb,eb⟩ := raiseEven φ step b (w ≫ z) hv f
    rw [← ea,← eb]
    apply hom
    have he : stageClass a' = stageClass b' := by
      rw [← ha,← hb,CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp,
        ConcreteCategory.comp_apply,ConcreteCategory.comp_apply]
      exact congrArg (A.map z) eq'
    exact Quotient.exact he
  choose n r hn using (fun x : G E i => evenRepresentatives i x)
  choose a ha using (fun x => (hn x).2)
  let ψ : G E i → D := fun x => φ (n x) (r x) (hn x).1 (a x)
  have rep (k t : ℕ) (e : tailStart i + k = 2*t) (b : Loop E i k) :
      ψ (cls b) = φ k t e b := agree _ e _ b (ha _)
  suffices ∀ x y, ψ (x+y) = ψ x + ψ y from ⟨AddMonoidHom.mk' ψ this,rep⟩
  intro x y
  let R := r x + r y
  let N := 2*R - tailStart i
  have hv : tailStart i + N = 2*R := by unfold N R; have := (hn x).1; omega
  have common (z : G E i) (hz : r z ≤ R) : ∃ b : Loop E i N, cls b = z := by
    have hle : n z ≤ N := by have := (hn z).1; omega
    obtain ⟨b,hb,_⟩ := raiseEven φ step (a z) (homOfLE hle) hv (hn z).1
    refine ⟨b,?_⟩
    change colimit.ι A N (stageClass b) = z
    rw [← hb]
    exact (ConcreteCategory.congr_hom (colimit.w A (homOfLE hle)) (stageClass (a z))).trans (ha z)
  obtain ⟨b,hb⟩ := common x (Nat.le_add_right _ _)
  obtain ⟨c,hc⟩ := common y (Nat.le_add_left _ _)
  rw [← hb,← hc,← stableSum b c 0,rep N R hv,rep N R hv,rep N R hv,add]

end Descent

/-- The tentative product of two representatives, before descent. -/
def productClass (a : Loop E i n) (b : Loop E j k) : G E (i+j) :=
  let z := (outputIndex e f).choose_spec
  cls (blockLoop h hm e f z.1 z.2 a b)

lemma productClass_eq (a : Loop E i n) (b : Loop E j k) :
    productClass h hm e f a b = cls (blockLoop h hm e f u v a b) := by
  have hl : l = (outputIndex e f).choose :=
    Nat.add_left_cancel (u.trans (outputIndex e f).choose_spec.1.symm)
  subst l
  rfl

lemma productHomotopic {a a' : Loop E i n} {b b' : Loop E j k}
    (ha : GenLoop.Homotopic a a') (hb : GenLoop.Homotopic b b') :
    productClass h hm e f a b = productClass h hm e f a' b' := by
  obtain ⟨l,u,v⟩ := outputIndex e f
  rw [productClass_eq h hm e f u v,productClass_eq h hm e f u v]
  exact congrArg (colimit.ι (stablePiDiagram E.obj (i+j)) l)
    (show stageClass (blockLoop h hm e f u v a b) =
      stageClass (blockLoop h hm e f u v a' b') from
        Quotient.sound (blockHomotopic h hm e f u v ha hb))

lemma productAddLeft (a a' : Loop E i n) (b : Loop E j k) :
    productClass h hm e f (GenLoop.transAt 0 a' a) b =
      productClass h hm e f a b + productClass h hm e f a' b := by
  obtain ⟨l,u,v⟩ := outputIndex e f
  simp only [productClass_eq h hm e f u v,blockTransLeft,stableSum]

lemma productAddRight (a : Loop E i n) (b b' : Loop E j k) :
    productClass h hm e f a (GenLoop.transAt 0 b' b) =
      productClass h hm e f a b + productClass h hm e f a b' := by
  obtain ⟨l,u,v⟩ := outputIndex e f
  simp only [productClass_eq h hm e f u v,blockTransRight,stableSum]

/-- Only two suspension identities remain after constructing the
finite products. These compare elements of the actual stable colimit. -/
structure Stabilizes (h : ∀ r, E.obj.stage (2*r) = X r) (hm : BasedProducts m) : Prop where
  left : ∀ (i j : ℤ) (n k r t : ℕ) (e : tailStart i + n = 2*r)
    (f : tailStart j + k = 2*t) (a : Loop E i n) (b : Loop E j k),
    productClass h hm (nextIndex e) f (twice a) b = productClass h hm e f a b
  right : ∀ (i j : ℤ) (n k r t : ℕ) (e : tailStart i + n = 2*r)
    (f : tailStart j + k = 2*t) (a : Loop E i n) (b : Loop E j k),
    productClass h hm e (nextIndex f) a (twice b) = productClass h hm e f a b

theorem stablePairing (hs : Stabilizes h hm) (i j : ℤ) :
    ∃ P : G E i →+ G E j →+ G E (i+j),
      ∀ (n k r t : ℕ) (e : tailStart i + n = 2*r) (f : tailStart j + k = 2*t)
        (a : Loop E i n) (b : Loop E j k), P (cls a) (cls b) = productClass h hm e f a b := by
  have right (n r : ℕ) (e : tailStart i + n = 2*r) (a : Loop E i n) :
      ∃ P : G E j →+ G E (i+j), ∀ k t (f : tailStart j + k = 2*t) (b : Loop E j k),
        P (cls b) = productClass h hm e f a b :=
    descendEven (fun _ _ f b => productClass h hm e f a b)
      (fun k t f b => hs.right i j n k r t e f a b)
      (fun _ _ f _ _ hb => productHomotopic h hm e f (.refl a) hb)
      (fun _ _ f b b' => productAddRight h hm e f a b b')
  choose φ hφ using right
  have ext (P Q : G E j →+ G E (i+j))
      (he : ∀ k t (f : tailStart j + k = 2*t) (b : Loop E j k), P (cls b) = Q (cls b)) :
      P = Q := by
    apply AddMonoidHom.ext
    intro y
    obtain ⟨k,t,f,b,rfl⟩ := evenRepresentatives j y
    exact he k t f b
  suffices ∃ P : G E i →+ G E j →+ G E (i+j),
      ∀ n r (e : tailStart i + n = 2*r) (a : Loop E i n), P (cls a) = φ n r e a by
    obtain ⟨P,hP⟩ := this
    exact ⟨P,fun n k r t e f a b => by rw [hP n r e,hφ n r e a k t f]⟩
  apply descendEven φ
  · intro n r e a
    apply ext
    intro k t f b
    rw [hφ _ _ _ _ k t f,hφ _ _ _ _ k t f,hs.left]
  · intro n r e a a' ha
    apply ext
    intro k t f b
    rw [hφ _ _ _ _ k t f,hφ _ _ _ _ k t f]
    exact productHomotopic h hm e f ha (.refl b)
  · intro n r e a a'
    apply ext
    intro k t f b
    rw [AddMonoidHom.add_apply,hφ _ _ _ _ k t f,hφ _ _ _ _ k t f,hφ _ _ _ _ k t f,
        productAddLeft]

theorem stableProducts (hs : Stabilizes h hm) : ∃ P, Induced h m P := by
  choose P hP using stablePairing h hm hs
  refine ⟨P,inducedOfBlock h hm P ?_⟩
  intro i j n k r t l e f u v a b
  rw [hP i j n k r t e f,productClass_eq h hm e f u v]

namespace CubeRotation
open Set
/-- A rational quarter turn on the centered square followed by clipping.
The inverse before clipping is a convex combination of signed coordinates.
Consequently a boundary point never enters the interior. -/
def den (s : I) : ℝ := (1-s.val)^2 + s.val^2
lemma den_pos (s : I) : 0 < den s := by
  unfold den
  nlinarith [sq_nonneg (s.val - 1/2)]

def rot (s : I) (x y : ℝ) := ((1-s.val)*x - s.val*y) / den s
def mid (x : I) := x.val - (1/2 : ℝ)
def clip (x : ℝ) : I := projIcc 0 1 zero_le_one (x+1/2)
def Edge (x : I) := x = 0 ∨ x = 1

lemma edge_pair (s : I) (x y : I) (h : Edge x ∨ Edge y) :
    Edge (clip (rot s (mid x) (mid y))) ∨ Edge (clip (rot s (mid y) (-mid x))) := by
  let a := rot s (mid x) (mid y)
  let b := rot s (mid y) (-mid x)
  have hx : mid x = (1-s.val)*a + s.val*b := by
    unfold a b rot
    field_simp [ne_of_gt (den_pos s)]
    unfold den
    ring
  have hy : mid y = (1-s.val)*b + s.val*(-a) := by
    unfold a b rot
    field_simp [ne_of_gt (den_pos s)]
    unfold den
    ring
  have inner (z : ℝ) (hz : ¬ Edge (clip z)) : -(1/2 : ℝ) < z ∧ z < 1/2 := by
    simp only [Edge,clip,projIcc_eq_zero,projIcc_eq_one,not_or,not_le] at hz
    constructor <;> linarith
  have mix (z : I) (u v : ℝ) (hz : mid z = (1-s.val)*u + s.val*v)
      (hu : -(1/2 : ℝ) < u ∧ u < 1/2) (hv : -(1/2 : ℝ) < v ∧ v < 1/2) : ¬ Edge z := by
    have hl := min_le_left u v
    have hr := min_le_right u v
    have h₁ : -(1/2 : ℝ) < mid z := by
      rw [hz]
      nlinarith [lt_min hu.1 hv.1, mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr s.2.2),
        mul_le_mul_of_nonneg_left hr s.2.1]
    have h₂ : mid z < 1/2 := by
      rw [hz]
      nlinarith [max_lt hu.2 hv.2, mul_le_mul_of_nonneg_left (le_max_left u v) (sub_nonneg.mpr s.2.2),
        mul_le_mul_of_nonneg_left (le_max_right u v) s.2.1]
    rintro (rfl|rfl)
    · norm_num [mid] at h₁
    · norm_num [mid] at h₂
  change Edge (clip a) ∨ Edge (clip b)
  by_contra! hn
  have ha := inner a hn.1
  have hb := inner b hn.2
  exact h.elim (mix x a b hx ha hb) (mix y b (-a) hy hb (by constructor <;> linarith))

variable {N : Type} [DecidableEq N] (p q : N)
def turn (s : I) (w : N → I) (z : N) : I :=
  if z = p then clip (rot s (mid (w p)) (mid (w q)))
  else if z = q then clip (rot s (mid (w q)) (-mid (w p)))
  else w z

lemma turn_boundary (hp : p ≠ q) (s : I) (w : N → I) (hw : w ∈ Cube.boundary N) :
    turn p q s w ∈ Cube.boundary N := by
  obtain ⟨i,hi⟩ := hw
  by_cases h : i = p ∨ i = q
  · have e : Edge (w p) ∨ Edge (w q) := h.elim (fun h => .inl (h ▸ hi)) (fun h => .inr (h ▸ hi))
    rcases edge_pair s _ _ e with a|b
    · exact ⟨p,by simpa only [turn,ite_true,Edge] using a⟩
    · exact ⟨q,by simpa only [turn,ite_eq_right hp.symm,ite_true,Edge] using b⟩
  push Not at h
  exact ⟨i,by simpa [turn,h.1,h.2] using hi⟩

lemma turn_cont : Continuous (fun z : I × (N → I) => turn p q z.1 z.2) := by
  apply continuous_pi
  intro i
  unfold turn
  split_ifs <;> try exact (continuous_apply i).comp continuous_snd
  all_goals
    apply (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).comp
    unfold rot mid
    have h : Continuous den := by unfold den; fun_prop
    fun_prop (disch := exact fun _ => ne_of_gt (den_pos _))

lemma turn_zero (w : N → I) : turn p q 0 w = w := by
  funext z
  unfold turn
  split_ifs with h h <;> subst_vars <;> simp [clip,rot,den,mid]

lemma turn_one (hp : p ≠ q) (w : N → I) :
    turn p q 1 w = fun z => if z = p then unitInterval.symm (w q) else w (Equiv.swap p q z) := by
  funext z
  by_cases a : z = p
  · subst z
    simp only [turn,ite_true,clip,rot,mid,den]
    convert projIcc_val (a := (0 : ℝ)) (b := 1) zero_le_one (unitInterval.symm (w q)) using 2
    rw [unitInterval.coe_symm_eq]
    norm_num
    ring
  by_cases b : z = q
  · subst z
    simp [turn,hp.symm,clip,rot,den,mid]
  simp [turn,a,b,Equiv.swap_apply_of_ne_of_ne a b]
end CubeRotation

open Equiv
def permute (a : Loop E i n) (π : Equiv.Perm (Fin (degree i n))) : Loop E i n :=
  ⟨⟨fun w => a (w ∘ π),a.1.continuous.comp (continuous_pi fun z => continuous_apply (π z))⟩,
    fun w hw => by
      apply GenLoop.boundary
      obtain ⟨x,hx⟩ := hw
      exact ⟨π.symm x,by simpa using hx⟩⟩

lemma swapNeg (a : Loop E i n) (p q : Fin (degree i n)) (hp : p ≠ q) :
    cls (permute a (swap p q)) = -cls a := by
  have hh : GenLoop.Homotopic (permute a (swap p q)) (GenLoop.symmAt q a) := by
    refine ⟨{ toFun := fun z => permute a (swap p q) (CubeRotation.turn p q z.1 z.2)
              continuous_toFun := (permute a (swap p q)).1.continuous.comp (CubeRotation.turn_cont p q)
              map_zero_left := ?_
              map_one_left := ?_
              prop' := ?_ }⟩
    · intro w
      exact congrArg (fun z => permute a (swap p q) z) (CubeRotation.turn_zero p q w)
    · intro w
      change a (CubeRotation.turn p q 1 w ∘ swap p q) = a (fun z => if z = q then unitInterval.symm (w q) else w z)
      apply congrArg
      funext z
      rw [CubeRotation.turn_one p q hp]
      simp [swap_apply_eq_iff]
    · intro t w hw
      exact (GenLoop.boundary (permute a (swap p q)) _ (CubeRotation.turn_boundary p q hp t w hw)).trans
        (GenLoop.boundary (permute a (swap p q)) w hw).symm
  have hs : stageClass (permute a (swap p q)) = -stageClass a :=
    (show stageClass (permute a (swap p q)) = stageClass (GenLoop.symmAt q a) from
      Quotient.sound hh).trans (HomotopyGroup.inv_spec (i := q) (p := a)).symm
  change colimit.ι (stablePiDiagram E.obj i) n (stageClass (permute a (swap p q))) = _
  rw [hs,map_neg]
  rfl

lemma permuteClass (π : Equiv.Perm (Fin (degree i n))) (a : Loop E i n) :
    cls (permute a π) = (Equiv.Perm.sign π : ℤ) • cls a := by
  induction π using Equiv.Perm.swap_induction_on with
  | one => simp only [map_one,Units.val_one,one_smul]; rfl
  | swap_mul π p q hp ih =>
    change cls (permute (permute a π) (swap p q)) = _
    rw [swapNeg _ p q hp,ih,Equiv.Perm.sign_mul,Equiv.Perm.sign_swap hp]
    simp

theorem squareClass (π : Equiv.Perm (Fin (degree i n))) (a b : Loop E i n)
    (hb : ∀ w, b w = a (w ∘ π ∘ π)) : cls b = cls a := by
  have he : b = permute a (π * π) := GenLoop.ext _ _ hb
  rw [he,permuteClass,Equiv.Perm.sign_mul,Int.units_mul_self]
  simp

namespace TailRotation
variable {A B C : ℕ}

/-- Rotate the last B+2 positions once. Two steps move the last
complex coordinate across a block of B cubical coordinates. -/
def cycle (v : C = A+B) : Perm (Fin (C+2)) :=
  let e := (finCongr ((congrArg (· + 2) v).trans (Nat.add_assoc A B 2))).trans finSumFinEquiv.symm
  (e.trans (Equiv.sumCongr (Equiv.refl _) (finRotate (B+2)))).trans e.symm

lemma cycleValue (v : C = A+B) (x : Fin (C+2)) :
    (cycle v x).val = if x.val < A then x.val else if x.val = C+1 then A else x.val+1 := by
  subst C
  have h : ∀ y : Fin (A+(B+2)),
      (cycle (show A+B = A+B from rfl) y).val =
        if y.val < A then y.val else if y.val = A+B+1 then A else y.val+1 := by
    intro y
    cases y using Fin.addCases with
    | left z =>
      have he : cycle (show A+B = A+B from rfl) (Fin.castAdd (B+2) z) = Fin.castAdd (B+2) z := by
        change finSumFinEquiv ((Equiv.sumCongr (Equiv.refl _) (finRotate _))
          (finSumFinEquiv.symm (Fin.castAdd (B+2) z))) = _
        rw [finSumFinEquiv_symm_apply_castAdd]
        rfl
      rw [he,Fin.val_castAdd,ite_eq_left z.isLt]
    | right z =>
      have he : cycle (show A+B = A+B from rfl) (Fin.natAdd A z) =
          Fin.natAdd A (finRotate _ z) := by
        change finSumFinEquiv ((Equiv.sumCongr (Equiv.refl _) (finRotate _))
          (finSumFinEquiv.symm (Fin.natAdd A z))) = _
        rw [finSumFinEquiv_symm_apply_natAdd]
        rfl
      rw [he,Fin.val_natAdd,Fin.val_natAdd,coe_finRotate]
      split_ifs <;> simp_all only [Fin.ext_iff, Fin.val_last] <;> omega
  exact h x

lemma cycleTwice (v : C = A+B) (x : Fin (C+2)) :
    (cycle v (cycle v x)).val =
      if x.val < A then x.val else if x.val < C then x.val+2 else A+(x.val-C) := by
  rw [cycleValue,cycleValue]
  split_ifs <;> omega

lemma positions (v : C = A+B) (v' : C+2 = (A+2)+B) (w : Fin (C+2) → I) :
    let z := w ∘ cycle v ∘ cycle v
    z (Fin.last (C+1)) = (w ∘ front v') (Fin.last (A+1)) ∧
    Fin.init z (Fin.last C) = Fin.init (w ∘ front v') (Fin.last A) ∧
    Fin.init (Fin.init z) ∘ front v = Fin.init (Fin.init (w ∘ front v')) ∧
    Fin.init (Fin.init z) ∘ back v = w ∘ back v' := by
  dsimp only [Function.comp_apply,Fin.init]
  refine ⟨?_,?_,?_,?_⟩
  · apply congrArg w
    apply Fin.ext
    rw [cycleTwice]
    change (if C+1 < A then C+1 else if C+1 < C then C+1+2 else A+(C+1-C)) = A+1
    split_ifs <;> omega
  · apply congrArg w
    apply Fin.ext
    rw [cycleTwice]
    change (if C < A then C else if C < C then C+2 else A+(C-C)) = A
    split_ifs <;> omega
  · funext x
    apply congrArg w
    apply Fin.ext
    simp only [Function.comp_apply,cycleTwice]
    change (if x.val < A then x.val else if x.val < C then x.val+2 else A+(x.val-C)) = x.val
    rw [ite_eq_left x.isLt]
  · funext x
    apply congrArg w
    apply Fin.ext
    simp only [Function.comp_apply,cycleTwice]
    change (if A+x.val < A then A+x.val else if A+x.val < C then A+x.val+2
      else A+(A+x.val-C)) = A+2+x.val
    split_ifs <;> omega
end TailRotation

theorem clsTwice (a : Loop E i n) : cls (twice a) = cls a := by
  change colimit.ι (stablePiDiagram E.obj i) (n+2) (stageClass (twice a)) = _
  rw [← twiceClass]
  exact ConcreteCategory.congr_hom (colimit.w (stablePiDiagram E.obj i)
    (homOfLE (Nat.le_add_right n 2))) (stageClass a)

abbrev Action (X : Levels) := ∀ r, I → I → X r → X (r+1)

def Follows (h : ∀ r, E.obj.stage (2*r) = X r) (D : Action X) : Prop :=
  ∀ (i : ℤ) (n r : ℕ) (e : tailStart i + n = 2*r) (a : Loop E i n) w,
    eval h (nextIndex e) (twice a) w =
      D r (w (Fin.last (degree i n+1))) (Fin.init w (Fin.last (degree i n)))
        (eval h e a (Fin.init (Fin.init w)))

def doubleAction {X : Levels} (δ : Doubles X) : Action X :=
  fun r x y z => δ r (suspMk _ x (suspMk _ y z))

theorem followsInterleave {δ : Doubles X} (he : ThomLevels.interleaves X δ E) :
    Follows (X := X) (fun r => (he r).1) (doubleAction δ) := by
  intro i n r e a w
  suffices ∀ (N : ℕ) (eq : N = 2*r) (x : E.obj.stage N) (s t : I),
      transport ((congrArg E.obj.stage (show N+2 = 2*(r+1) by omega)).trans (he (r+1)).1)
        (E.obj.structureMap (N+1) (suspMk _ s (E.obj.structureMap N (suspMk _ t x)))) =
        doubleAction δ r s t (transport ((congrArg E.obj.stage eq).trans (he r).1) x) from
    this _ e (a (Fin.init (Fin.init w))) (w (Fin.last _)) (Fin.init w (Fin.last _))
  intro N eq x s t
  subst N
  refine (shiftAcross (he r).2.1 (he (r+1)).1 (he r).2.2.2 s
    (E.obj.structureMap _ (suspMk _ t x))).trans ?_
  rw [shiftAcross (he r).1 (he r).2.1 (he r).2.2.1]
  rfl

lemma evalIndex {s : ℕ} (p : r = s) (g : tailStart i + n = 2*s)
    (a : Loop E i n) w :
    eval h g a w = transport (congrArg X p) (eval h e a w) := by
  subst s
  rfl

def LeftSquare (m : Products X) (D : Action X) : Prop :=
  ∀ r t s z x y,
    m (r+1) t (D r s z x) y =
      transport (congrArg X (Nat.add_right_comm r t 1)) (D (r+t) s z (m r t x y))

theorem stableLeft {D : Action X} (hd : Follows h D) (hl : LeftSquare m D)
    (a : Loop E i n) (b : Loop E j k) :
    productClass h hm (nextIndex e) f (twice a) b = productClass h hm e f a b := by
  obtain ⟨l,u,v⟩ := outputIndex e f
  have u' : tailStart (i+j) + (l+2) = 2*(r+1+t) := by omega
  have v' : degree (i+j) (l+2) = degree i (n+2) + degree j k := by
    unfold degree at *; omega
  rw [productClass_eq h hm (nextIndex e) f u' v',productClass_eq h hm e f u v,
    ← clsTwice (blockLoop h hm e f u v a b)]
  apply squareClass (TailRotation.cycle v)
  intro w
  apply transport_inj ((congrArg E.obj.stage u').trans (h (r+1+t)))
  let z := w ∘ TailRotation.cycle v ∘ TailRotation.cycle v
  change eval h u' (blockLoop h hm (nextIndex e) f u' v' (twice a) b) w =
    eval h u' (twice (blockLoop h hm e f u v a b)) z
  rw [blockEval,hd _ _ _ e,evalIndex h (nextIndex u) (Nat.add_right_comm r t 1) u',
    hd _ _ _ u,blockEval,hl]
  obtain ⟨p,q,g,k'⟩ := TailRotation.positions v v' w
  unfold z
  erw [p,q,g,k']

/-- Sliding a double suspension from the second input to the output
only needs a homotopy on compact parameter spaces, fixed on the wedge. -/
def RightSquare (m : Products X) (D : Action X) : Prop :=
  ∀ (Z : Type) [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    (r t : ℕ) (x : C(Z,X r)) (y : C(Z,X t)) (a b : C(Z,I)),
    ∃ H : C(I × Z,X (r+t+1)),
      (∀ z, H (0,z) = m r (t+1) (x z) (D t (a z) (b z) (y z))) ∧
      (∀ z, H (1,z) = D (r+t) (a z) (b z) (m r t (x z) (y z))) ∧
      ∀ s z, x z = (X r).point ∨ y z = (X t).point ∨
          CubeRotation.Edge (a z) ∨ CubeRotation.Edge (b z) →
        H (s,z) = (X (r+t+1)).point

lemma liftHom {A B : BasedSpace.{0}} (p : A = B) {N : ℕ}
    (x y : CubicalLoop N A) (H : C(I × (Fin N → I),B))
    (h₀ : ∀ w, H (0,w) = transport p (x w)) (h₁ : ∀ w, H (1,w) = transport p (y w))
    (hfix : ∀ s w, w ∈ Cube.boundary (Fin N) → H (s,w) = B.point) :
    GenLoop.Homotopic x y := by
  cases p
  exact ⟨{ toFun := H
           continuous_toFun := H.continuous
           map_zero_left := h₀
           map_one_left := h₁
           prop' := fun s w hw => (hfix s w hw).trans (GenLoop.boundary x w hw).symm }⟩

lemma frontInit {A B C : ℕ} (v : C = A+B) (v' : C+2 = A+(B+2)) (w : Fin (C+2) → I) :
    w ∘ front v' = Fin.init (Fin.init w) ∘ front v := by
  funext x
  apply congrArg w
  exact Fin.ext rfl

lemma backInit {A B C : ℕ} (v : C = A+B) (v' : C+2 = A+(B+2)) (w : Fin (C+2) → I) :
    Fin.init (Fin.init (w ∘ back v')) = Fin.init (Fin.init w) ∘ back v ∧
    (w ∘ back v') (Fin.last (B+1)) = w (Fin.last (C+1)) ∧
    Fin.init (w ∘ back v') (Fin.last B) = Fin.init w (Fin.last C) := by
  subst C
  exact ⟨rfl,rfl,rfl⟩

theorem stableRight {D : Action X} (hd : Follows h D) (hr : RightSquare m D)
    (a : Loop E i n) (b : Loop E j k) :
    productClass h hm e (nextIndex f) a (twice b) = productClass h hm e f a b := by
  obtain ⟨l,u,v⟩ := outputIndex e f
  have v' : degree (i+j) (l+2) = degree i n + degree j (k+2) := by
    unfold degree at *; omega
  have u' : tailStart (i+j) + (l+2) = 2*(r+(t+1)) := nextIndex u
  rw [productClass_eq h hm e (nextIndex f) u' v',productClass_eq h hm e f u v,
    ← clsTwice (blockLoop h hm e f u v a b)]
  apply congrArg (colimit.ι (stablePiDiagram E.obj (i+j)) (l+2))
  apply Quotient.sound
  let Z := Fin (degree (i+j) l + 2) → I
  let x : C(Z,X r) := ⟨fun w => eval h e a (Fin.init (Fin.init w) ∘ front v),
    (evalCont h e a).comp (continuous_pi fun p => continuous_apply (front v p).castSucc.castSucc)⟩
  let y : C(Z,X t) := ⟨fun w => eval h f b (Fin.init (Fin.init w) ∘ back v),
    (evalCont h f b).comp (continuous_pi fun p => continuous_apply (back v p).castSucc.castSucc)⟩
  let s : C(Z,I) := ⟨fun w => w (Fin.last _),continuous_apply _⟩
  let z : C(Z,I) := ⟨fun w => Fin.init w (Fin.last _),continuous_apply _⟩
  obtain ⟨H,h₀,h₁,hfix⟩ := hr Z r t x y s z
  apply liftHom ((congrArg E.obj.stage (nextIndex u)).trans (h (r+t+1)))
    (blockLoop h hm e (nextIndex f) u' v' a (twice b)) (twice (blockLoop h hm e f u v a b)) H
  · intro w
    change H (0,w) = eval h u' (blockLoop h hm e (nextIndex f) u' v' a (twice b)) w
    obtain ⟨p,q,g⟩ := backInit v v' w
    rw [h₀,blockEval,hd _ _ _ f]
    erw [frontInit v v' w,p,q,g]
    rfl
  · intro w
    change H (1,w) = eval h (nextIndex u) (twice (blockLoop h hm e f u v a b)) w
    rw [h₁,hd _ _ _ u,blockEval]
    rfl
  · rintro d w ⟨p,hp⟩
    apply hfix
    rcases Fin.eq_castSucc_or_eq_last p with ⟨p,rfl⟩|rfl
    · rcases Fin.eq_castSucc_or_eq_last p with ⟨p,rfl⟩|rfl
      · rcases cover v p with ⟨p,rfl⟩|⟨p,rfl⟩
        · exact .inl (evalBoundary h e a _ ⟨p,hp⟩)
        · exact .inr (.inl (evalBoundary h f b _ ⟨p,hp⟩))
      · exact .inr (.inr (.inr hp))
    · exact .inr (.inr (.inl hp))

namespace ComplexProduct
open ThomLevels JointTopology.Bundles JointTopology.Bundles.Grass JointTopology.Bundles.Frames
open scoped OnePoint
open private smashFacts from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomLevels
variable (T : Thom)

lemma actCast {r s : ℕ} (p : r = s) (x : T.A.level r) :
    T.R.act (finCongr p) x = transport (congrArg T.A.level p) x := by
  subst s
  exact T.R.id r x

lemma pairPoint {A B : BasedSpace.{0}} {x : A} {y : B} (h : x = A.point ∨ y = B.point) :
    pairClass (X := A) (Y := B) x y = (smash A B).point :=
  Quot.sound ⟨h,Or.inl rfl⟩

/-- Extend the finite representative homotopies to arbitrary compact
families, still constant whenever one input is the basepoint. -/
theorem swapCompact {Z : Type} [TopologicalSpace Z] [CompactSpace Z]
    (r t : ℕ) (x : C(Z,T.A.level r)) (y : C(Z,T.A.level t)) :
    ∃ H : C(I × Z,T.A.level (r+t)), (∀ z, H (0,z) = T.R.mul r t (x z) (y z)) ∧
      (∀ z, H (1,z) = transport (congrArg T.A.level (Nat.add_comm t r))
        (T.R.mul t r (y z) (x z))) ∧
      ∀ s z, x z = T.A.pt r ∨ y z = T.A.pt t → H (s,z) = T.A.pt (r+t) := by
  obtain ⟨N,a,ha⟩ := T.finite r Z x
  obtain ⟨M,b,hb⟩ := T.finite t Z y
  obtain ⟨f,g,⟨H⟩,fg⟩ := T.swap r t N M
  let A := compactify (Utotal r N)
  let B := compactify (Utotal t M)
  let : CompactSpace A := T.A.compact r N
  let : CompactSpace B := T.A.compact t M
  let : T2Space A := T.A.haus r N
  let : T2Space B := T.A.haus t M
  let c : C(Z,smash A B) :=
    ⟨fun z => pairClass (X := A) (Y := B) (a z) (b z),
      (smashFacts A B).1.comp (a.continuous.prodMk b.continuous)⟩
  have formula (v : A) (w : B) :
      let p := pairClass (X := A) (Y := B) v w
      f p = T.R.mul r t ((T.A.U r).inc N v) ((T.A.U t).inc M w) ∧
      g p = T.R.act (finCongr (Nat.add_comm t r))
        (T.R.mul t r ((T.A.U t).inc M w) ((T.A.U r).inc N v)) := by
    by_cases h : v = A.point
    · dsimp only
      erw [pairPoint (.inl h),f.point_eq,g.point_eq,h,T.A.basedInc,T.R.left,T.R.right,
        (T.R.act _).point_eq]
      exact ⟨rfl,rfl⟩
    by_cases k : w = B.point
    · dsimp only
      erw [pairPoint (.inr k),f.point_eq,g.point_eq,k,T.A.basedInc,T.R.right,T.R.left,
        (T.R.act _).point_eq]
      exact ⟨rfl,rfl⟩
    change OnePoint (Utotal r N) at v
    change OnePoint (Utotal t M) at w
    cases v using OnePoint.rec with
    | infty => exact (h rfl).elim
    | coe v =>
      cases w using OnePoint.rec with
      | infty => exact (k rfl).elim
      | coe w =>
        obtain ⟨⟨a',v'⟩,rfl⟩ := evaluationSurj (Models.standard ℂ r N) Charts.span_surjective v
        obtain ⟨⟨b',w'⟩,rfl⟩ := evaluationSurj (Models.standard ℂ t M) Charts.span_surjective w
        exact fg a' b' v' w'
  refine ⟨⟨fun p => H (p.1,c p.2),H.continuous.comp
    (continuous_fst.prodMk (c.continuous.comp continuous_snd))⟩,?_,?_,?_⟩
  · intro z
    erw [← ha z,← hb z]
    exact (H.map_zero_left (c z)).trans (formula (a z) (b z)).1
  · intro z
    erw [← ha z,← hb z,← actCast T (Nat.add_comm t r)]
    exact (H.map_one_left (c z)).trans (formula (a z) (b z)).2
  · intro s z hz
    have base : c z = (smash A B).point := by
      apply pairPoint
      rcases hz with hx|hy
      · exact Or.inl ((T.A.U r).emb N |>.injective <| (ha z).trans (hx.trans (T.A.basedInc r N).symm))
      · exact Or.inr ((T.A.U t).emb M |>.injective <| (hb z).trans (hy.trans (T.A.basedInc t M).symm))
    change H (s,c z) = _
    rw [base]
    exact (H.eq_fst s (Set.mem_singleton _)).trans f.point_eq

lemma mulFirst {r s : ℕ} (h : r = s) (t : ℕ) (x : T.A.level r) (y : T.A.level t) :
    T.R.mul s t (transport (congrArg T.A.level h) x) y =
      transport (congrArg T.A.level (congrArg (· + t) h)) (T.R.mul r t x y) := by
  subst s
  rfl

lemma mulSecond (r : ℕ) {t s : ℕ} (h : t = s) (x : T.A.level r) (y : T.A.level t) :
    T.R.mul r s x (transport (congrArg T.A.level h) y) =
      transport (congrArg T.A.level (congrArg (r + ·) h)) (T.R.mul r t x y) := by
  subst s
  rfl

lemma transportTrans {A B C : BasedSpace.{0}} (h : A = B) (k : B = C) (x : A) :
    transport k (transport h x) = transport (h.trans k) x := by cases h; cases k; rfl

lemma assoc (r s t : ℕ) x y z :
    transport (congrArg T.A.level (Nat.add_assoc r s t)) (T.R.mul (r+s) t (T.R.mul r s x y) z) =
      T.R.mul r (s+t) x (T.R.mul s t y z) := by
  rw [← actCast T (Nat.add_assoc r s t),T.R.assoc]

def line (a b : I) : T.A.level 1 :=
  doubleAction T.d 0 a b (T.R.η 0 (OnePoint.some 0))

lemma lineCont : Continuous (fun p : I × I => line T p.1 p.2) :=
  (T.d 0).hom.continuous.comp ((continuous_suspMk _).comp
    (continuous_fst.prodMk ((continuous_suspMk _).comp
      (continuous_snd.prodMk continuous_const))))

lemma edgeAction (r : ℕ) (a b : I) (x : T.A.level r)
    (h : CubeRotation.Edge a ∨ CubeRotation.Edge b) :
    doubleAction T.d r a b x = T.A.pt (r+1) :=
  IntegralBordism.doubleEdge (IntegralBordism.identityMiddle T) r a b x (or_assoc.mp h)

lemma lineFormula (r : ℕ) (a b : I) (x : T.A.level r) :
    doubleAction T.d r a b x =
      transport (congrArg T.A.level (Nat.add_comm 1 r)) (T.R.mul 1 r (line T a b) x) := by
  by_cases h : CubeRotation.Edge a ∨ CubeRotation.Edge b
  · rw [edgeAction T r a b x h,line,edgeAction T 0 a b _ h,T.R.left]
    exact (transportPoint (congrArg T.A.level (Nat.add_comm 1 r))).symm
  simp only [CubeRotation.Edge,not_or] at h
  have eq : line T a b = T.R.η 1 (OnePoint.some (fun _ => (⟨chart a,chart b⟩ : ℂ))) := by
    unfold line doubleAction
    rw [T.coord _ a b h.1.1 h.1.2 h.2.1 h.2.2,ThomRingSpec.shift,T.R.add,actCast]
    have ev : (Fin.append (fun _ : Fin 1 => (⟨chart a,chart b⟩ : ℂ)) (0 : Fin 0 → ℂ)) =
        fun _ => (⟨chart a,chart b⟩ : ℂ) := by
      funext k
      fin_cases k
      rfl
    rw [ev]
    rfl
  rw [eq,← actCast]
  exact T.coord r a b h.1.1 h.1.2 h.2.1 h.2.2 x

theorem leftSquare : LeftSquare T.R.mul (doubleAction T.d) := by
  intro r t a b x y
  rw [lineFormula,lineFormula,mulFirst T (Nat.add_comm 1 r),← assoc,transportTrans,transportTrans]

theorem rightSquare : RightSquare T.R.mul (doubleAction T.d) := by
  intro Z _ _ _ r t x y a b
  let c : C(Z,T.A.level 1) := ⟨fun z => line T (a z) (b z),
    (lineCont T).comp (a.continuous.prodMk b.continuous)⟩
  obtain ⟨H,h₀,h₁,hfix⟩ := swapCompact T r 1 x c
  let p := congrArg T.A.level (Nat.add_right_comm r 1 t)
  refine ⟨⟨fun z => transport p (T.R.mul (r+1) t (H z) (y z.2)),
    (transportContinuous p).comp
      (pairCont (thomBased T) H.continuous (y.continuous.comp continuous_snd))⟩,?_,?_,?_⟩
  · intro z
    change transport p (T.R.mul (r+1) t (H (0,z)) (y z)) = _
    rw [h₀,lineFormula,mulSecond T r (Nat.add_comm 1 t),← assoc,transportTrans]
    rfl
  · intro z
    change transport p (T.R.mul (r+1) t (H (1,z)) (y z)) = _
    rw [h₁]
    change transport p (T.R.mul (r+1) t
      (transport _ (T.R.mul 1 r (line T (a z) (b z)) (x z))) (y z)) = _
    rw [← lineFormula,leftSquare T,transportTrans]
    rfl
  · intro s z hz
    change transport p (T.R.mul (r+1) t (H (s,z)) (y z)) = _
    by_cases hy : y z = T.A.pt t
    · rw [hy,T.R.right]
      exact transportPoint p
    have hx : x z = T.A.pt r ∨ c z = T.A.pt 1 := by
      rcases hz with hx|hz
      · exact .inl hx
      exact .inr (edgeAction T 0 (a z) (b z) _ (hz.resolve_left hy))
    rw [hfix s z hx,T.R.left]
    exact transportPoint p

/-- The actual block products of the complex tower descend to biadditive
products on its interleaved stable homotopy groups, in every integer degree. -/
theorem induced : ∃ P, Induced (X := T.A.level) (fun r => (T.stages r).1) T.R.mul P := by
  apply stableProducts _ (thomBased T)
  exact ⟨fun _ _ _ _ _ _ e f a b =>
      stableLeft _ (thomBased T) e f (followsInterleave T.stages) (leftSquare T) a b,
    fun _ _ _ _ _ _ e f a b =>
      stableRight _ (thomBased T) e f (followsInterleave T.stages) (rightSquare T) a b⟩

end ComplexProduct

theorem thomComparison (T : Thom) (B : Middle) (g : B.E ⟶ T.E) (hg : first B T g) :
    ∃ (P : PiMul T.E) (U : PiMul B.E),
      Induced (X := T.A.level) (fun r => (T.stages r).1) T.R.mul P ∧
      Induced (X := B.X) (fun r => (B.stages r).1) B.mul U ∧ Compatible U P g := by
  obtain ⟨P,hP⟩ := ComplexProduct.induced T
  obtain ⟨U,hU,hc⟩ := middleInduced T B g hg hP
  exact ⟨P,U,hP,hU,hc⟩

namespace OrthProduct
set_option synthInstance.maxHeartbeats 140000
open OrthogonalSpec ConvolutionSpec IndexGeometry.TOP05.Convolution
open PushoutProduct (rotate rotateCircle consV consStd rotS consDecomp)
open scoped RealInnerProductSpace OnePoint
variable {N : ℕ}

def mirror (u : V N) : J N N :=
  OnePoint.some (IntegralBordism.LoopThom.mirror u)

lemma mirrorSquare (u : V N) : compose (mirror u) (mirror u) = unit N := by
  let F := Submodule.reflection (Submodule.span ℝ {u})ᗮ
  have e (x : V N) : sends (mirror u) x (F x) := ⟨_,rfl,zero_add _⟩
  apply jext
  intro x
  have g := (e x).comp (e (F x))
  have he : F (F x) = x := Submodule.reflection_reflection _ _
  rw [he] at g
  exact ⟨_,g,sUnit x⟩

lemma mirrorContinuous (u : I → V N) (hu : Continuous u) (hn : ∀ s, u s ≠ 0) :
    Continuous (fun s => mirror (u s)) := by
  let f (s : I) := IntegralBordism.LoopThom.mirror (u s)
  suffices Continuous f from OnePoint.continuous_coe.comp this
  apply continuous_induced_rng.mpr
  apply Continuous.prodMk _ continuous_const
  apply continuous_pi
  intro x
  change Continuous (fun s => (IntegralBordism.LoopThom.mirror (u s)).emb x)
  simp only [IntegralBordism.LoopThom.mirror_apply]
  have : ContinuousSMul ℝ (V N) := by unfold V EuclideanSpace; infer_instance
  fun_prop (disch := exact fun s => pow_ne_zero _ (norm_ne_zero_iff.mpr (hn s)))

def rearrange (π : Perm (Fin N)) : J N N :=
  perm (fun x => WithLp.toLp 2 (x.ofLp ∘ π)) (by
    intro x y
    simp only [PiLp.inner_apply]
    exact Equiv.sum_comp π (fun i => inner ℝ (x i) (y i)))

lemma permSends (π : Perm (Fin N)) (x : V N) :
    sends (rearrange π) x (WithLp.toLp 2 (x.ofLp ∘ π)) :=
  ⟨_,rfl,zero_add _⟩

def common (N : ℕ) : V N := WithLp.toLp 2 (fun _ => 1)

lemma swapMirror (p q : Fin N) (hp : p ≠ q) :
    Joined (rearrange (swap p q)) (mirror (common N)) := by
  let u := IntegralBordism.LoopThom.diff p q
  have eq : rearrange (swap p q) = mirror u := by
    apply jext
    intro x
    refine ⟨_,permSends _ x,?_⟩
    refine ⟨IntegralBordism.LoopThom.mirror u,rfl,?_⟩
    change (0 : V N) + (IntegralBordism.LoopThom.mirror u).emb x = _
    rw [zero_add]
    simpa only [IntegralBordism.LoopThom.reindex, Equiv.symm_swap] using
      IntegralBordism.LoopThom.mirror_swap hp x
  rw [eq]
  let z (s : I) := (1-s.val) • u + s.val • common N
  have hz (s : I) : z s ≠ 0 := by
    have h : z s p = 1 := by
      simp [z,u,IntegralBordism.LoopThom.diff,common,EuclideanSpace.single,hp]
    intro e
    rw [e] at h
    exact zero_ne_one h
  exact ⟨{ toFun := fun s => mirror (z s)
           continuous_toFun := mirrorContinuous z (by unfold z; fun_prop) hz
           source' := by simp [z]
           target' := by simp [z] }⟩

lemma joinedComp {a b c : ℕ} {i i' : J a b} {j j' : J b c}
    (h : Joined i i') (k : Joined j j') : Joined (compose j i) (compose j' i') := by
  obtain ⟨p⟩ := h
  obtain ⟨q⟩ := k
  exact ⟨{toFun := fun s => compose (q s) (p s)
          continuous_toFun := Enriched.compC.comp (q.continuous.prodMk p.continuous)
          source' := by rw [p.source,q.source]
          target' := by rw [p.target,q.target]}⟩

lemma permParity (π : Perm (Fin N)) :
    Joined (rearrange π) (if Perm.sign π = 1 then unit N else mirror (common N)) := by
  induction π using Perm.swap_induction_on with
  | one =>
    have e : rearrange (1 : Perm (Fin N)) = unit N :=
      jext (fun x => ⟨x,permSends 1 x,sUnit x⟩)
    simp [e,Joined.refl]
  | swap_mul π p q hp ih =>
    have e : rearrange (swap p q * π) = compose (rearrange π) (rearrange (swap p q)) :=
      jext (fun x => ⟨_,permSends _ x,(permSends _ x).comp (permSends π _)⟩)
    rw [e,Perm.sign_mul,Perm.sign_swap hp]
    have a := joinedComp (swapMirror p q hp) ih
    rcases Int.units_eq_one_or (Perm.sign π) with he|he <;>
      simpa [he,mirrorSquare] using a

variable {a b : ℕ}

open IntegralBordism.Paired (joinLeft joinRight changeDim actChange)

lemma consSucc (x : V a) (z : ℝ) (i : Fin a) :
    consV z x i.succ = x i := by simp [consV]

lemma rotPerm (a b : ℕ) :
    rotate a b = rearrange (Fin.cycleRange (⟨a,Nat.lt_succ_of_le (Nat.le_add_right a b)⟩ : Fin (a+b+1))) := by
  let p : Fin (a+b+1) := ⟨a, by omega⟩
  apply jext
  intro x
  obtain ⟨z,w,rfl⟩ := consDecomp x
  obtain ⟨x,y,rfl⟩ := decomp (a := a) (b := b) w
  refine ⟨_,rotS z x y,?_⟩
  have he : WithLp.toLp 2 ((consV z (joinV x y)).ofLp ∘ p.cycleRange) =
      joinV x (consV z y) := by
    ext i
    change consV z (joinV x y) (p.cycleRange i) = joinV x (consV z y) i
    cases i using Fin.addCases (m := a) (n := b+1) with
    | left i =>
      have h : Fin.castAdd (b+1) i < p := i.isLt
      have eq : p.cycleRange (Fin.castAdd (b+1) i) = (Fin.castAdd b i).succ :=
        Fin.ext (Fin.coe_cycleRange_of_lt h)
      rw [eq,consSucc,joinLeft,joinLeft]
    | right i =>
      rw [joinRight]
      cases i using Fin.cases with
      | zero =>
        have h : Fin.natAdd a (0 : Fin (b+1)) = p := rfl
        rw [h,Fin.cycleRange_self,PushoutProduct.headCons,PushoutProduct.headCons]
      | succ i =>
        have h : p < Fin.natAdd a i.succ := by simp [p,Fin.lt_def]
        rw [Fin.cycleRange_of_gt h]
        change consV z (joinV x y) (Fin.natAdd a i).succ = _
        rw [consSucc,consSucc,joinRight]
  exact he ▸ permSends p.cycleRange (consV z (joinV x y))

lemma rotJoined (r n : ℕ) : Joined (rotate (2*r) n) (unit _) := by
  rw [rotPerm]
  have h := permParity (Fin.cycleRange (⟨2*r,by omega⟩ : Fin (2*r+n+1)))
  simpa [Fin.sign_cycleRange,pow_mul] using h

lemma consJoin (x : V a) (y : V b) (z : ℝ) :
    sends (changeDim (Nat.add_right_comm a b 1)) (consV z (joinV x y)) (joinV (consV z x) y) := by
  apply IntegralBordism.Paired.changeSends
  intro k
  obtain ⟨i,rfl⟩ := (finCongr (Nat.add_right_comm a b 1)).symm.surjective k
  rw [Equiv.apply_symm_apply]
  cases i using Fin.addCases with
  | left i =>
    rw [joinLeft]
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      change consV z (joinV x y) (Fin.castAdd b i).succ = _
      rw [consSucc,consSucc,joinLeft]
  | right i =>
    have eq : (finCongr (Nat.add_right_comm a b 1)).symm (Fin.natAdd (a+1) i) =
        (Fin.natAdd a i).succ := by
      apply Fin.ext
      change a+1+i.val = a+i.val+1
      omega
    rw [eq,consSucc,joinRight,joinRight]

lemma leftCircle (a b : ℕ) (t : I) :
    directSum (circle a t) (unit b) =
      compose (changeDim (Nat.add_right_comm a b 1)) (circle (a+b) t) := by
  unfold circle
  split
  · apply jext
    intro z
    obtain ⟨x,y,rfl⟩ := decomp z
    exact ⟨_,(consStd _ x).ds (sUnit y),(consStd _ _).comp (consJoin _ _ _)⟩
  · simp

variable (R : Sp.{0})

def stepAt (n : ℕ) (s : I) (x : R.val.level n) : R.val.level (n+1) :=
  R.val.act (circle n s) x

def stepPair : Action (orthLevels R) :=
  fun n s z x => stepAt R (2*n+1) s (stepAt R (2*n) z x)

lemma stepCast {m n : ℕ} (p : m = n) (s : I) (x : R.val.level m) :
    stepAt R n s (transport (congrArg R.val.level p) x) =
      transport (congrArg R.val.level (congrArg (· + 1) p)) (stepAt R m s x) := by
  subst n
  rfl

lemma stepPairFollows :
    Follows (E := restrict R) (X := orthLevels R) (fun _ => rfl) (stepPair R) := by
  intro i n r e x w
  let z := x (Fin.init (Fin.init w))
  let t := w (Fin.last (degree i n+1))
  let s := Fin.init w (Fin.last (degree i n))
  change transport (congrArg R.val.level (nextIndex e))
      (stepAt R (tailStart i+n+1) t (stepAt R (tailStart i+n) s z)) =
    stepAt R (2*r+1) t (stepAt R (2*r) s (transport (congrArg R.val.level e) z))
  rw [stepCast R e,stepCast R (congrArg (· + 1) e)]

variable {R}
def evenPair (q : Pairing R R R) : Products (orthLevels R) := fun r t x y =>
  transport (congrArg R.val.level (Nat.mul_add 2 r t).symm) (q.pair (2*r) (2*t) x y)

lemma stepLeft (q : Pairing R R R) (a b : ℕ) (s : I) (x : R.val.level a) (y : R.val.level b) :
    q.pair (a+1) b (stepAt R a s x) y =
      transport (congrArg R.val.level (Nat.add_right_comm a b 1))
        (stepAt R (a+b) s (q.pair a b x y)) := by
  have he := q.nat (circle a s) (unit b) x y
  rw [R.property.identity,leftCircle,R.property.composition,actChange] at he
  exact he

lemma stepRight (q : Pairing R R R) (a b : ℕ) (s : I) (x : R.val.level a) (y : R.val.level b) :
    q.pair a (b+1) x (stepAt R b s y) =
      R.val.act (rotate a b) (stepAt R (a+b) s (q.pair a b x y)) := by
  have he := q.nat (unit a) (circle b s) x y
  rw [R.property.identity,← rotateCircle,R.property.composition] at he
  exact he

lemma leftSquare (q : Pairing R R R) : LeftSquare (evenPair q) (stepPair R) := by
  intro r t s z x y
  change transport (congrArg R.val.level (Nat.mul_add 2 (r+1) t).symm)
      (q.pair (2*r+1+1) (2*t) (stepAt R (2*r+1) s (stepAt R (2*r) z x)) y) =
    transport _ (stepAt R (2*(r+t)+1) s (stepAt R (2*(r+t)) z (evenPair q r t x y)))
  unfold evenPair
  rw [stepLeft,stepLeft,stepCast R (Nat.add_right_comm (2*r) (2*t) 1),
    stepCast R (Nat.mul_add 2 r t).symm,stepCast R (congrArg (· + 1) (Nat.mul_add 2 r t).symm)]
  simp only [ComplexProduct.transportTrans]

lemma pairStepCont (R : Sp.{0}) (n : ℕ) {Z : Type} [TopologicalSpace Z]
    {s : Z → I} {x : Z → R.val.level n} (hs : Continuous s) (hx : Continuous x) :
    Continuous (fun z => stepAt R n (s z) (x z)) :=
  (R.property.continuous _ _).comp (((continuous_circle n).comp hs).prodMk hx)

lemma stepBase (R : Sp.{0}) (n : ℕ) (s : I) :
    stepAt R n s (R.val.level n).point = (R.val.level (n+1)).point :=
  R.property.based _

lemma stepEdge (R : Sp.{0}) (n : ℕ) (s : I) (hs : CubeRotation.Edge s) (x : R.val.level n) :
    stepAt R n s x = (R.val.level (n+1)).point := by
  unfold stepAt
  rw [StableTests.Tower.circle_edge n hs,R.property.infinity]

lemma rightSquare (q : Pairing R R R) : RightSquare (evenPair q) (stepPair R) := by
  intro Z _ _ _ r t x y a b
  obtain ⟨p⟩ := rotJoined r (2*t)
  obtain ⟨w⟩ := rotJoined r (2*t+1)
  let n := 2*r+2*t
  let c (z : Z) := q.pair (2*r) (2*t) (x z) (y z)
  have hc : Continuous c :=
    (q.cont _ _).comp (@intoK.{0} Z (R.val.level (2*r) × R.val.level (2*t))
      _ instTopologicalSpaceProd _ _ (x.continuous.prodMk y.continuous))
  let H (d : I × Z) := R.val.act (w d.1) (stepAt R (n+1) (a d.2)
    (R.val.act (p d.1) (stepAt R n (b d.2) (c d.2))))
  have hH : Continuous H := (R.property.continuous _ _).comp
    ((w.continuous.comp continuous_fst).prodMk
      (pairStepCont R _ (a.continuous.comp continuous_snd)
        ((R.property.continuous _ _).comp ((p.continuous.comp continuous_fst).prodMk
          (pairStepCont R _ (b.continuous.comp continuous_snd) (hc.comp continuous_snd))))))
  let eq := congrArg R.val.level (Nat.mul_add 2 r (t+1)).symm
  refine ⟨⟨fun d => transport eq (H d),(transportContinuous eq).comp hH⟩,?_,?_,?_⟩
  · intro z
    change transport eq (H (0,z)) = transport eq
      (q.pair (2*r) (2*t+1+1) (x z)
        (stepAt R (2*t+1) (a z) (stepAt R (2*t) (b z) (y z))))
    simp only [H,w.source,p.source,stepRight]
    rfl
  · intro z
    change transport eq (H (1,z)) = stepAt R (2*(r+t)+1) (a z)
      (stepAt R (2*(r+t)) (b z) (evenPair q r t (x z) (y z)))
    simp only [H,w.target,p.target,R.property.identity,evenPair]
    rw [stepCast R (Nat.mul_add 2 r t).symm,stepCast R (congrArg (· + 1) (Nat.mul_add 2 r t).symm)]
  · intro s z hz
    have he : H (s,z) = (R.val.level (n+2)).point := by
      change R.val.act (w s) (stepAt R (n+1) (a z) (R.val.act (p s)
        (stepAt R n (b z) (q.pair (2*r) (2*t) (x z) (y z))))) = _
      rcases hz with hx|hy|ha|hb
      · erw [hx,q.left,stepBase,R.property.based,stepBase,R.property.based]; rfl
      · erw [hy,q.right,stepBase,R.property.based,stepBase,R.property.based]; rfl
      · erw [stepEdge R _ _ ha,R.property.based]; rfl
      · erw [stepEdge R _ _ hb,R.property.based,stepBase,R.property.based]; rfl
    exact (congrArg (transport eq) he).trans (transportPoint eq)

theorem induced [MonoidalCategory Sp.{0}] (d : ∀ A B : Sp.{0}, Day A B (A ⊗ B))
    (R : Sp.{0}) [MonObj R] :
    ∃ Q, Induced (E := restrict R) (X := orthLevels R) (fun _ => rfl) (orthMul d R) Q := by
  let q := postPair (pairing (d R R)) (show Map _ _ from MonObj.mul (X := R))
  apply stableProducts _ (orthBased d R)
  exact ⟨fun _ _ _ _ _ _ e f a b =>
      stableLeft _ (orthBased d R) e f (stepPairFollows R) (leftSquare q) a b,
    fun _ _ _ _ _ _ e f a b =>
      stableRight _ (orthBased d R) e f (stepPairFollows R) (rightSquare q) a b⟩

end OrthProduct

open ConvolutionSpec OrthogonalSpec
/-- After supplying the two geometric comparison maps it suffices to
test the second on the ordinary stable groups. Both coefficient products
and their compatibility are conclusions. -/
theorem ofComparison [Preadditive TelescopeSpec.H.{0}]
    [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}]
    {d : ∀ A B : Sp.{0}, Day A B (A ⊗ B)}
    {s : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n}
    (p : ℕ) (hp : p.Prime) (R : Sp.{0}) [MonObj R] [IsCommMonObj R]
    (T : Thom) (B : Middle) (f : B.E ⟶ T.E) (g : B.E ⟶ restrict R)
    (hf : first B T f) (hg : second d s R B g) (hl : OnGroups (LocalizationSpec.away p hp) g) :
    Localizes (LocalizationSpec.away p hp) f g ∧
    ∃ (P : PiMul T.E) (Q : PiMul (restrict R)) (U : PiMul B.E),
      Induced (X := T.A.level) (fun r => (T.stages r).1) T.R.mul P ∧
      Induced (X := orthLevels R) (fun _ => rfl) (orthMul d R) Q ∧
      Induced (X := B.X) (fun r => (B.stages r).1) B.mul U ∧
      Compatible U P f ∧ Compatible U Q g := by
  obtain ⟨P,U,hP,hU,hf'⟩ := thomComparison T B f hf
  obtain ⟨Q,hQ⟩ := OrthProduct.induced d R
  exact ⟨roofLocalizes p hp hf.1 hl,P,Q,U,hP,hQ,hU,hf',compatible hU hQ g hg.1⟩


section Integral
variable [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}]
  {d : ∀ A B : Sp.{0}, Day A B (A ⊗ B)}
  {s : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n}
  {A R : Sp.{0}} [MonObj A] [MonObj R]

omit [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}] in
lemma moveLevel {A R : Sp.{0}} (k : Map A R) {a b : ℕ} (p : a = b) (x : A.val.level a) :
    k.level b (transport (congrArg A.val.level p) x) =
      transport (congrArg R.val.level p) (k.level a x) := by
  subst b
  rfl

theorem monHomProducts (h : Coherent d s) (k : A ⟶ R) [IsMonHom k] :
    OnProducts (orthMul d A) (orthMul d R)
      (fun r => (show Map A R from k).level (2*r)) := by
  intro r t x y
  let p := (d A A).p (2*r) (2*t) x y
  have eq := congrArg (fun f : A ⊗ A ⟶ R =>
    (show Map _ _ from f).level (2*r+2*t) p) (IsMonHom.mul_hom k)
  change (show Map _ _ from k).level _
      ((show Map _ _ from MonObj.mul (X := A)).level _ ((d A A).p (2*r) (2*t) x y)) =
    (show Map _ _ from MonObj.mul (X := R)).level _
      ((show Map _ _ from k ⊗ₘ k).level _ ((d A A).p (2*r) (2*t) x y)) at eq
  rw [h.2.2.1] at eq
  exact (moveLevel (show Map A R from k) (Nat.mul_add 2 r t).symm
    ((show Map _ _ from MonObj.mul (X := A)).level _ p)).trans
      (congrArg (transport (congrArg R.val.level (Nat.mul_add 2 r t).symm)) eq)

theorem secondComp (h : Coherent d s) (B : Middle) (g : B.E ⟶ restrict A)
    (hg : second d s A B g) (k : A ⟶ R) [IsMonHom k] :
    second d s R B (g ≫ restriction.map k) := by
  let b := evenMap (X := B.X) (Y := orthLevels A)
    (fun r => (B.stages r).1) (fun _ => rfl) g
  let a := (show Map _ _ from k)
  change OnProducts B.mul (orthMul d A) b ∧ _ at hg
  refine ⟨?_,?_,?_⟩
  · intro r t x y
    exact (congrArg (a.level _) (hg.1 r t x y)).trans
      (monHomProducts h k r t (b r x) (b t y))
  · exact (congrArg (a.level 0) hg.2.1).trans
      (congrArg (fun f : 𝟙_ Sp.{0} ⟶ R => (show Map _ _ from f).level 0 (s 0 ⟨unit 0⟩))
        (IsMonHom.one_hom k))
  · intro r t e
    obtain ⟨p,hp,he,hx⟩ := hg.2.2 r t e
    exact ⟨p,hp,he,fun x => (congrArg (a.level _) (hx x)).trans (a.natural _ _)⟩

def IntegralModel (d : ∀ A B : Sp.{0}, Day A B (A ⊗ B))
    (s : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n) (A : Sp.{0}) [MonObj A] : Prop :=
  ∃ (T : Thom) (B : Middle) (f : B.E ⟶ T.E) (g : B.E ⟶ restrict A),
    first B T f ∧ second d s A B g ∧ stableEquivalences g

def StrictLocalization (A : Sp.{0}) [MonObj A] (p : ℕ) (hp : p.Prime) : Prop :=
  ∃ (R : Sp.{0}) (_ : MonObj R) (_ : IsCommMonObj R) (k : A ⟶ R),
    IsMonHom k ∧ OnGroups (LocalizationSpec.away p hp) (restriction.map k)
end Integral

lemma precomposeEquivalence {S : Submonoid ℤ} {E F D : StructuredBordismSpec.Seq}
    {g : E ⟶ F} {k : F ⟶ D} (hg : stableEquivalences g) (hk : OnGroups S k) :
    OnGroups S (g ≫ k) := by
  intro i
  rw [CategoryTheory.Functor.map_comp]
  exact (IsLocalizedModule.comp_iff_of_bijective_right S (groupMap ((stableGroupFunctor i).map g))
    ((ConcreteCategory.isIso_iff_bijective ((stableGroupFunctor i).map g)).mp (hg i))).mpr (hk i)

/-- Reduction separating the integral change of coordinates from the
construction of a strictly multiplicative localization map. -/
theorem ofIntegral
    (models : ∀ [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}]
      (d : ∀ A B : Sp.{0}, Day A B (A ⊗ B))
      (s : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n),
      Coherent d s → ∃ (A : Sp.{0}) (_ : MonObj A) (_ : IsCommMonObj A),
        IntegralModel d s A ∧ ∀ p hp, StrictLocalization A p hp) :
    StructuredBordismSpec.result := by
  intro _ _ _ d s h p hp
  obtain ⟨A,m,c,⟨T,B,f,g,hf,hg,he⟩,loc⟩ := models d s h
  obtain ⟨R,n,e,k,hk,hl⟩ := loc p hp
  have hcomp := secondComp h B g hg k
  exact ⟨R,n,e,T,B,f,g ≫ restriction.map k,hf,hcomp,
    ofComparison p hp R T B f _ hf hcomp (precomposeEquivalence he hl)⟩

/-- The same Day product and sphere coordinates are used for the integral
Thom comparison and its strict localization at each prime. -/
theorem base : StructuredBordismSpec.result := by
  apply ofIntegral
  intro _ _ d s h
  obtain ⟨A, m, c, T, B, f, g, hf, hg, he⟩ := IntegralBordism.model d s h
  have model : IntegralModel d s A := ⟨T, B, f, g, hf, hg, he⟩
  refine ⟨A, m, c, model, ?_⟩
  intro p hp
  exact StrictBordismLocalization.localize d s h A p hp model

end IndexGeometry.TOP05.StructuredBordism
