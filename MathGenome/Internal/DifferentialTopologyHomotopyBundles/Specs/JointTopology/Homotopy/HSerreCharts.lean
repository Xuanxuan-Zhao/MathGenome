import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HSerreH

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex P202.Cellular
open P202Specs.RelativeSingularChains P202Specs.SingularChains
universe u v
namespace JointTopology.Homotopy.HSerreCharts
open HCG HReplacements.Spec C4_2.Spec HFiberSystem.Spec HFilteredNatural
open HSerreH (Base)
open C4_3 HLayer HAttachBoundary HLayerMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable (M : Type v) [AddCommGroup M] (q : ℕ)
abbrev windowH := ordinaryFunctor.{0,0,u} ℤ ℤ ⋙ win (q : ℤ) ⋙ homCoeff M

def comparisonType : Prop :=
  ∀ (M : Type v) [AddCommGroup M] (q : ℕ), Nonempty (H.{u,v} M q ≅ windowH M q)

abbrev Summands (X : Base.{u}) := ∀ p (a : Cell X.B p),
  (H M q).obj (fiber X.s p a) ⟶ (homCoeff M).obj (row X.s q p)

def Boundary (η : ∀ p, Ori p) (X : Base.{u}) (T : Moves X.s)
    (ι : Summands M q X) : Prop :=
  ∃ d : ∀ p, row X.s q (p+1) ⟶ row X.s q p, (∀ p, Triple X.s q p (d p)) ∧
    ∀ p (a : Cell X.B (p+1)), ∃ (n : ℕ) (N : Normalization a n) (w : Fin n → ℤ),
      Signs N (η (p+1)) (fun _ => η p) w ∧ Lifts N ∧
      ι (p+1) a ≫ (homCoeff M).map (d p) =
        ∑ i, w i • ((H M q).map (TopCat.ofHom (T (HAttachBoundary.route N i))) ≫ ι p (N.c i))

def Natural (X Y : Base.{u}) (T : Moves Y.s) (ι : Summands M q X) (κ : Summands M q Y) : Prop :=
  ∀ (e : C(X.E,Y.E)) (b : C(X.B,Y.B)) (w : ∀ x, Y.s (e x) = b (X.s x))
    (c : CellularMap X.B Y.B) (J : b.Homotopy c.map)
    (G : C(mappingPath X.s,mappingPath Y.s)) (h : Over X.s Y.s c.map G),
    (∀ x (y : hofib X.s x), G (forgetK y).val =
      (forgetK (move Y.s (J.evalAt x) (image X.s Y.s e b w y))).val) →
    ∀ F : ∀ x, C(hofib X.s x,hofib Y.s (b x)), (∀ x y, F x y = image X.s Y.s e b w y) →
    ∀ p (a : Cell X.B p) (D : Disks c.map p a),
    let x := characteristic X.B p a (origin p)
    ι p a ≫ (homCoeff M).map ((win (deg q p)).map (relativeMap (ordinaryFunctor ℤ ℤ)
      (onLayer X.s Y.s c.map p G h ⟨c.skeletal p,c.skeletal (p+1)⟩))) =
      ∑ i, D.sign i • ((H M q).map (TopCat.ofHom (F x)) ≫
        (H M q).map (TopCat.ofHom (T (J.evalAt x))) ≫
        (H M q).map (TopCat.ofHom (T (HLayerMap.route D i))) ≫ κ p (D.c i))

def result : Prop :=
  ∀ (η : ∀ p, Ori p), (∀ p, Fundamental p (η p)) →
  ∀ (M : Type v) [AddCommGroup M] (q : ℕ) (T : ∀ X : Base.{u}, Moves X.s),
    (∀ X, Correct X.s (T X)) → (∀ X, HA X.s (T X) M q) →
    ∃ ι : ∀ X : Base.{u}, Summands M q X,
      (∀ X p, IsIso (Sigma.desc (ι X p))) ∧
      (∀ X, Boundary M q η X (T X) (ι X)) ∧
      ∀ X Y, Natural M q X Y (T Y) (ι X) (ι Y)
end JointTopology.Homotopy.HSerreCharts
