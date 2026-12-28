import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HAdjunction
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_23

noncomputable section
open CategoryTheory Opposite
universe u
namespace JointTopology.Homotopy.Equivariant.Simplicial
variable {G : Type u} [Group G] {F : Diagram G} {X : GSSet G}

def curryOrbit (p : (L G).obj F ⟶ X) : F ⟶ (Phi G).obj X where
  app B := {
    app n := ↾fun v => ⟨fun x => p.hom.app n (pair F B.unop x v), fun g x =>
      ConcreteCategory.congr_hom (NatTrans.congr_app (p.comm g) n)
        (pair F B.unop x v)⟩
    naturality n m t := by
      apply ConcreteCategory.hom_ext
      intro v
      apply Subtype.ext
      funext x
      exact p.hom.naturality_apply t (pair F B.unop x v) }
  naturality B C a := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro v
    apply Subtype.ext
    funext x
    exact congrArg (p.hom.app n) (pair_relation F a.unop x v).symm

def descendOrbit (q : F ⟶ (Phi G).obj X) (n : SimplexCategoryᵒᵖ) :
    Spec.Coend F n → X.V.obj n :=
  Quot.lift (fun p => ((q.app (op p.1)).app n p.2.2).val p.2.1) (by
    intro p r h
    cases h with
    | @arrow A B a x v =>
      have e := ConcreteCategory.congr_hom (NatTrans.congr_app (q.naturality a.op) n) v
      exact congrArg (fun f : Spec.OrbitMaps X A n => f.val x) e.symm)

def uncurryOrbit (q : F ⟶ (Phi G).obj X) : (L G).obj F ⟶ X where
  hom := {
    app n := ↾(descendOrbit q n)
    naturality n m t := by
      apply ConcreteCategory.hom_ext
      intro z
      refine Quot.inductionOn z ?_
      rintro ⟨A,x,v⟩
      exact congrArg (fun f : Spec.OrbitMaps X A m => f.val x)
        ((q.app (op A)).naturality_apply t v) }
  comm g := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro z
    refine Quot.inductionOn z ?_
    rintro ⟨A,x,v⟩
    exact ((q.app (op A)).app n v).property g x

def coendCore (G : Type u) [Group G] : Adjunction.CoreHomEquiv (L G) (Phi G) where
  homEquiv F X := {
    toFun := curryOrbit
    invFun := uncurryOrbit
    left_inv p := by
      apply Action.hom_ext
      apply SSet.hom_ext
      intro n
      apply ConcreteCategory.hom_ext
      intro z
      exact Quot.inductionOn z (fun _ => rfl)
    right_inv _ := by rfl }
  homEquiv_naturality_left_symm f g := by
    apply Action.hom_ext
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro z
    exact Quot.inductionOn z (fun _ => rfl)
  homEquiv_naturality_right _ _ := by rfl

def orbitAdj (G : Type u) [Group G] := Adjunction.mkOfHomEquiv (coendCore G)

theorem coendAdjunction : Spec.coendAdjunction.{u} := by
  intro G _
  refine ⟨orbitAdj G, ?_⟩
  unfold orbitAdj
  rw [Adjunction.mkOfHomEquiv_homEquiv]
  intros
  rfl

variable (A : Orbit G) (V : SSet.{u})

def tensorIso : (L G).obj ((diagramTensor A).obj V) ≅ (orbitTensor A).obj V where
  hom := {
    hom := {
      app n := ↾(Quot.lift (r := Spec.Glue ((diagramTensor A).obj V) n)
        (fun p => (p.2.2.1.val p.2.1,p.2.2.2)) (by
          intro p q h
          cases h
          rfl))
      naturality _ _ _ := by
        apply ConcreteCategory.hom_ext
        intro z
        exact Quot.inductionOn z (fun _ => rfl) }
    comm g := by
      apply SSet.hom_ext
      intro n
      apply ConcreteCategory.hom_ext
      intro z
      refine Quot.inductionOn z ?_
      rintro ⟨B,x,a,v⟩
      exact congrArg (fun y => (y,v)) (a.property g x) }
  inv := {
    hom := {
      app n := ↾fun p => pair ((diagramTensor A).obj V) A p.1 (𝟙 A,p.2)
      naturality _ _ _ := by rfl }
    comm _ := by rfl }
  hom_inv_id := by
    apply Action.hom_ext
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro z
    refine Quot.inductionOn z ?_
    rintro ⟨B,x,a,v⟩
    exact pair_relation ((diagramTensor A).obj V) a x (𝟙 A,v)
  inv_hom_id := by rfl

def tensorNatIso : diagramTensor A ⋙ L G ≅ orbitTensor A :=
  NatIso.ofComponents (tensorIso A) (by
    intro V W f
    apply Action.hom_ext
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro z
    exact Quot.inductionOn z (fun _ => rfl))

theorem tensorComparison : Spec.tensorComparison.{u} := by
  intro G _ A
  exact ⟨tensorNatIso A, by intros; rfl⟩

variable {A V}
def atIdentity (p : (diagramTensor A).obj V ⟶ F) : V ⟶ F.obj (op A) where
  app n := ↾fun v => (p.app (op A)).app n (𝟙 A,v)
  naturality n m t := by
    apply ConcreteCategory.hom_ext
    intro v
    exact (p.app (op A)).naturality_apply t ((𝟙 A,v) : (((diagramTensor A).obj V).obj (op A)).obj n)

def extendIdentity (q : V ⟶ F.obj (op A)) : (diagramTensor A).obj V ⟶ F where
  app B := {
    app n := ↾fun p => (F.map p.1.op).app n (q.app n p.2)
    naturality n m t := by
      apply ConcreteCategory.hom_ext
      rintro ⟨a,v⟩
      change (F.map a.op).app m (q.app m (V.map t v)) = _
      rw [q.naturality_apply]
      exact (F.map a.op).naturality_apply t (q.app n v) }
  naturality B C b := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    rintro ⟨a,v⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp a.op b) n) (q.app n v)

variable (A)
def diagramCore : Adjunction.CoreHomEquiv (diagramTensor A) (evaluation A) where
  homEquiv V F := {
    toFun := atIdentity
    invFun := extendIdentity
    left_inv p := by
      apply NatTrans.ext
      funext B
      apply SSet.hom_ext
      intro n
      apply ConcreteCategory.hom_ext
      rintro ⟨a,v⟩
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (p.naturality a.op) n)
        ((𝟙 A,v) : (((diagramTensor A).obj V).obj (op A)).obj n)).symm
    right_inv q := by
      apply SSet.hom_ext
      intro n
      apply ConcreteCategory.hom_ext
      intro v
      change (F.map (𝟙 (op A))).app n (q.app n v) = q.app n v
      rw [F.map_id]
      rfl }
  homEquiv_naturality_left_symm _ _ := by rfl
  homEquiv_naturality_right _ _ := by rfl

def diagramAdj := Adjunction.mkOfHomEquiv (diagramCore A)

theorem diagramEvaluation : Spec.diagramEvaluation.{u} := by
  intro G _ A
  refine ⟨diagramAdj A, ?_⟩
  unfold diagramAdj
  rw [Adjunction.mkOfHomEquiv_homEquiv]
  intros
  rfl

theorem orbitEvaluation : Spec.orbitEvaluation.{u} := by
  intro G _ A
  refine ⟨((diagramAdj A).comp (orbitAdj G)).ofNatIsoLeft (tensorNatIso A), ?_⟩
  intro V X p n v x
  rw [Adjunction.homEquiv_ofNatIsoLeft_apply, Adjunction.comp_homEquiv]
  unfold diagramAdj orbitAdj
  rw [Adjunction.mkOfHomEquiv_homEquiv, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

/-- The tensor's first factor is precisely the upstream simplicial Yoneda object. -/
theorem diagramTensor_obj (V : SSet.{u}) (B : Orbit G) (n : SimplexCategoryᵒᵖ) :
    (((diagramTensor A).obj V).obj (op B)).obj n =
      ((((representable G).obj A).obj (op B)).obj n × V.obj n) := rfl

variable {A} {B : Orbit G}

def diagramTensorMap (a : A ⟶ B) (V : SSet.{u}) :
    (diagramTensor A).obj V ⟶ (diagramTensor B).obj V where
  app _ := copiesMap (fun b => b ≫ a) (𝟙 V)
  naturality _ _ _ := by rfl

def orbitTensorMap (a : A ⟶ B) (V : SSet.{u}) :
    (orbitTensor A).obj V ⟶ (orbitTensor B).obj V where
  hom := copiesMap a.val (𝟙 V)
  comm g := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    rintro ⟨x,v⟩
    exact congrArg (fun y => (y,v)) (a.property g x)

theorem tensorIso_natural (a : A ⟶ B) (V : SSet.{u}) :
    (L G).map (diagramTensorMap a V) ≫ (tensorIso B V).hom =
      (tensorIso A V).hom ≫ orbitTensorMap a V := by
  apply Action.hom_ext
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro z
  exact Quot.inductionOn z (fun _ => rfl)

end JointTopology.Homotopy.Equivariant.Simplicial
