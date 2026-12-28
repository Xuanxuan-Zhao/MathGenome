import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.OrderedEulerSquare
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_10
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.CupProduct

open CategoryTheory P202Specs.CupProduct P202Specs.CohomologyPairs P202.CupProduct
open P202Specs.SingularChains
open Top03Specs.LocalSingular (vertex simplexArrow precompose)
namespace JointTopology.Characteristic
namespace EulerPairing
open BOrientationSpec BundleOrientationSpec ThomSpec ThomSumSpec EulerSpec ProjectiveFormula
open LocalSystems (System tensor RelativeCochain)
open scoped TensorProduct Simplicial
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000
attribute [-instance] AddCommGroup.toIntModule
universe w
variable {X : Type w} [TopologicalSpace X] {V : VBundle ℝ X} {L : System.{0,0,w} ℤ X}

/-- Multiply the two coordinates in the chosen trivialization. -/
def pair (g : L ⟶ constLine ℤ X) :
    tensor (X := TopCat.of X) L L ⟶ constLine ℤ X where
  app x := ModuleCat.ofHom ((LinearMap.mul' ℤ ℤ).comp
    (TensorProduct.map (g.app x).hom (g.app x).hom))
  naturality := by
    intro x y p
    have nat (a : L.obj x) : g.app y (L.map p a) = g.app x a :=
      ConcreteCategory.congr_hom (g.naturality p) a
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro a b
    change Int.mul (g.app y (L.map p a)) (g.app y (L.map p b)) = Int.mul (g.app x a) (g.app x b)
    rw [nat,nat]

lemma pair_eval (g : L ⟶ constLine ℤ X) (x) (a b : L.obj x) :
    (pair g).app x (a ⊗ₜ[ℤ] b) = Int.mul (g.app x a) (g.app x b) := rfl

def readLine (O : Orientation V) (t : constLine ℤ X ≅ O.system) :
    line V O ℤ ⟶ constLine ℤ X :=
  (Functor.whiskerLeft O.system collapse.hom) ≫ t.inv

def extendMap (O : Orientation V) : O.system ⟶ line V O ℤ :=
  Functor.whiskerLeft O.system collapse.inv

lemma unit_square (e : ℤ ≃ₗ[ℤ] ℤ) : e 1 * e 1 = 1 := by
  have h : ∀ t : ℤ, e t = t * e 1 := by
    intro t
    simpa only [smul_eq_mul,mul_one] using e.map_smul t (1 : ℤ)
  have hu : IsUnit (e 1) :=
    isUnit_iff_exists_inv'.mpr ⟨e.symm 1,(h _).symm.trans (e.apply_symm_apply _)⟩
  rcases Int.isUnit_iff.mp hu with he|he <;> rw [he] <;> decide

/-- A change of frame changes both coordinates by the same unit. -/
lemma gen_square (O : Orientation V) (t : constLine ℤ X ≅ O.system) (x : X)
    (b : Frame V x) :
    (pair (readLine O t)).app ⟨x⟩
      (BundleOrientationSpec.image V O ℤ x (BOrientation.gen V b) ⊗ₜ[ℤ]
       BundleOrientationSpec.image V O ℤ x (BOrientation.gen V b)) = (1 : ℤ) := by
  have h := unit_square (((BOrientation.basis V b).trans (O.fiber x)).trans
    (t.symm.app ⟨x⟩).toLinearEquiv)
  simp only [LinearEquiv.trans_apply,BOrientation.basis_apply,one_smul] at h
  rw [pair_eval]
  have he : (readLine O t).app ⟨x⟩ (BundleOrientationSpec.image V O ℤ x (BOrientation.gen V b)) =
      t.inv.app ⟨x⟩ (O.fiber x (BOrientation.gen V b)) := by
    change t.inv.app _ (collapse.hom.app _ (scalarMap ℤ _ (O.fiber x (BOrientation.gen V b)))) = _
    rw [EulerLaws.scalarInv]
    exact congrArg (t.inv.app ⟨x⟩) (Iso.inv_hom_id_apply (collapse.app _) _)
  rw [he]
  exact h

lemma face_eval (g : L ⟶ constLine ℤ X) {p n : ℕ} (a : LocalSystems.Cochain L p)
    (f : ⦋p⦌ ⟶ ⦋n⦌) (s : Simplex (TopCat.of X) n) :
    g.app ⟨vertex s 0⟩ (CupCapSpec.readFace a f s) =
      g.app ⟨vertex (precompose f.op s) 0⟩ (a (precompose f.op s)) := by
  have nat (y : LocalSystems.Fiber L s) :
      g.app ⟨vertex (precompose f.op s) 0⟩ (CupCapSpec.along L f s y) = g.app ⟨vertex s 0⟩ y :=
    ConcreteCategory.congr_hom (g.naturality (simplexArrow f.op s)) y
  rw [← nat,CupCapSpec.readFace,LinearEquiv.apply_symm_apply]

lemma cupRep (μ : NaturalCohomologyRing.{0,w} ℤ) (g : L ⟶ constLine ℤ X)
    {p n : ℕ} (h : p+p=n) (a b : LocalSystems.Cochain L p) {v : H ℤ (TopCat.of X) p}
    (ha : Rep v (fun s => g.app ⟨vertex s 0⟩ (a s)))
    (hb : Rep v (fun s => g.app ⟨vertex s 0⟩ (b s))) :
    Rep (n := n) (h ▸ (μ.ring (TopCat.of X)).product p p v v)
      (fun s => (pair g).app ⟨vertex s 0⟩ (CupCapSpec.cup h a b s)) := by
  subst n
  obtain ⟨z,hz,ez⟩ := ha
  obtain ⟨w,hw,ew⟩ := hb
  obtain ⟨c,hc,ec⟩ := (μ.ring (TopCat.of X)).represents p p z w
  rw [hz,hw] at ec
  refine ⟨c,ec.symm,fun s => ?_⟩
  rw [hc,cup_single,one_mul,ez,ew]
  unfold CupCapSpec.cup
  dsimp only
  erw [pair_eval,face_eval,face_eval]
  rfl

/-- A twisted primitive maps to a primitive of the difference of ordinary cocycles. -/
lemma exactRep (g : L ⟶ constLine ℤ X) {n : ℕ} (hn : 0 < n)
    (a b : LocalSystems.Cochain L n) {v u : H ℤ (TopCat.of X) n}
    (ha : Rep v (fun s => g.app ⟨vertex s 0⟩ (a s)))
    (hb : Rep u (fun s => g.app ⟨vertex s 0⟩ (b s)))
    (h : CupCapSpec.exactIn (X := TopCat.of X) L ∅ ∅ n (a-b)) : v = u := by
  cases n with
  | zero => omega
  | succ k =>
    obtain ⟨w,hw,ew⟩ := h
    obtain ⟨z,rfl,ez⟩ := ha
    obtain ⟨y,rfl,ey⟩ := hb
    let c := imageCochain (R := ℤ) g k ⟨w,hw.1⟩
    rw [← sub_eq_zero,← map_sub,homologyπ_eq_zero_iff_positive]
    refine ⟨c,?_⟩
    apply (Finsupp.basisSingleOne : Module.Basis _ ℤ (Chains ℤ (TopCat.of X) (k+1))).ext
    intro s
    rw [Finsupp.coe_basisSingleOne,cocycleValue_sub,LinearMap.sub_apply,ez,ey]
    unfold c
    rw [image_delta,image_single]
    change g.app _ (LocalSystems.coboundary L k w s) = _
    rw [ew,Pi.sub_apply,map_sub]

open EulerLawsSpec
variable (O : Orientation V) (t : constLine ℤ X ≅ O.system)

lemma change_id (d : CupCapSpec.Change (X := TopCat.of X) (Lines V V O O) (Lines V V O O))
    (hd : ∀ x a b, d.app x (a ⊗ₜ[ℤ] b) =
      (reduceLine V O ℤ).app x a ⊗ₜ[ℤ] (reduceLine V O ℤ).app x b)
    (x) (z : (Lines V V O O).obj x) : d.app x z = z := by
  have e (a) : (reduceLine V O ℤ).app x a = a := EulerLaws.scalarCollapse _ _
  induction z using TensorProduct.inductionOn with
  | tmul a b => rw [hd,e,e]
  | add a b i j => rw [map_add,i,j]

lemma orientedRep (hp : 0 < V.rank) (v : H ℤ (TopCat.of X) V.rank)
    (hv : ∀ a : cycles ℤ (base X) (line V O ℤ) V.rank,
      Submodule.Quotient.mk a = euler V O ℤ hp →
      Rep v (fun s => (readLine O t).app ⟨vertex s 0⟩ (a.val.val s))) :
    ∃ a : cycles ℤ (base X) (constLine ℤ X) V.rank,
      Submodule.Quotient.mk a = orientedEuler V O ℤ hp t ∧ Rep v a.val.val := by
  obtain ⟨u,hu⟩ := Submodule.Quotient.mk_surjective _ (integralEuler V O hp)
  obtain ⟨a,ha,ea⟩ := (JointTopology.Euler.images V O ℤ hp).1 u hu
  obtain ⟨b,hb,eb⟩ := (JointTopology.Euler.images V O ℤ hp).2 t u hu
  obtain ⟨z,hz,ez⟩ := hv a ha
  refine ⟨b,hb,z,hz,fun s => ?_⟩
  rw [ez,eb]
  dsimp only
  rw [ea]
  dsimp only
  erw [EulerLaws.scalarInv]
  change t.inv.app _ (collapse.hom.app _ (collapse.inv.app _ (u.val.val s))) =
    (Int.castRingHom ℤ) (t.inv.app _ (u.val.val s))
  have h := Iso.inv_hom_id_apply (collapse.app (O.system.obj ⟨vertex s 0⟩)) (u.val.val s)
  erw [h]
  simp

/-- Pass from the scalar-extended Euler cocycle to every integral representative. -/
lemma readSum (S : Orientation (V.sum V)) (hs : 0 < (V.sum V).rank)
    (g : line (V.sum V) S ℤ ⟶ constLine ℤ X)
    (v : H ℤ (TopCat.of X) (V.rank + V.rank))
    (c : cycles ℤ (base X) (line (V.sum V) S ℤ) (V.sum V).rank)
    (hc : Submodule.Quotient.mk c = euler _ S ℤ hs)
    (hv : Rep (n := (V.sum V).rank) (rankEq V V ▸ v)
      (fun s => g.app ⟨vertex s 0⟩ (c.val.val s))) :
    ReadsTop (V.sum V) (rankEq V V).symm hs S (extendMap S ≫ g) v := by
  obtain ⟨u,hu⟩ := isImage_exists (R := ℤ) g (euler _ S ℤ hs) rfl hs
  have he := rep_unique hv (hu c hc)
  intro a ha
  obtain ⟨b,hb,eb⟩ := (JointTopology.Euler.images _ S ℤ hs).1 a ha
  obtain ⟨z,hz,ez⟩ := hu b hb
  refine ⟨z,hz.trans he.symm,fun s => ?_⟩
  rw [ez]
  exact congrArg (g.app ⟨vertex s 0⟩) ((eb s).trans (EulerLaws.scalarInv _ _))

end
end EulerPairing

open EulerPairing BOrientationSpec BundleOrientationSpec ThomSpec ThomSumSpec EulerSpec ProjectiveFormula
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 3000000
attribute [-instance] AddCommGroup.toIntModule
universe w

theorem orderedEulerSquare : orderedEulerSquareType.{w} := by
  intro X _ μ V hp S hs O t
  obtain ⟨i,j,d,ord,hd,a,b,c,_,ha,hb,hc,_,_,hex⟩ :=
    EulerLaws.sum V V O O S hp hp hs ℤ
  let g := pair (readLine O t)
  refine ⟨extendMap S ≫ j.hom ≫ g,?_,?_⟩
  · intro x b f hf
    have h := BOrientation.oriented V b f hf
    obtain ⟨z,hz,_,hj⟩ := ord x _ _ _ _ h h
    refine ⟨z,hz,?_⟩
    change g.app ⟨x⟩ (j.hom.app ⟨x⟩ (collapse.inv.app _ (S.fiber x z))) = (1:ℤ)
    rw [← EulerLaws.scalarInv]
    change g.app ⟨x⟩ (j.hom.app ⟨x⟩ (BundleOrientationSpec.image _ S ℤ x z)) = (1:ℤ)
    rw [hj]
    exact gen_square O t x b
  obtain ⟨v,hv⟩ := isImage_exists (R := ℤ) (readLine O t) (euler V O ℤ hp) rfl hp
  obtain ⟨u,hu,huv⟩ := orientedRep O t hp v hv
  refine ⟨u,hu,v,huv,readSum S hs (j.hom ≫ g) _ c hc ?_⟩
  obtain ⟨y,hy⟩ := isImage_exists (R := ℤ) (j.hom ≫ g) (euler _ S ℤ hs) rfl hs
  have hcup := cupRep μ (readLine O t) (rankEq V V) a.val.val b.val.val (hv a ha) (hv b hb)
  unfold CupCapSpec.coMap at hex
  simp only [change_id O d hd] at hex
  have eqn := exactRep g hs _ _ hcup (hy c hc) hex
  rw [eqn]
  exact hy c hc

end JointTopology.Characteristic
