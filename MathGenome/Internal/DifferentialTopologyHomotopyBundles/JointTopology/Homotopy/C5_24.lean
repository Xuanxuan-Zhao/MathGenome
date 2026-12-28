import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_24
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HAdjunction
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HOrbitPushout
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.GroupTheory.QuotientGroup.Basic

noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
universe u v
namespace JointTopology.Homotopy.Equivariant.Simplicial.Cells
variable {G : Type u} [Group G]

private abbrev free (G : Type u) [Group G] : Orbit G := ⟨⊥⟩

private def probe {A : Orbit G} (x : Coset A.subgroup) : free G ⟶ A :=
  ⟨fun q => QuotientGroup.quotientBot q • x, by
    intro g q
    refine Quotient.inductionOn' (show G ⧸ (⊥ : Subgroup G) from q) ?_
    intro k
    exact mul_smul g k x⟩

/- A coset specifies a map from the free orbit. Restriction along it is
   compatible with the coend relations and recovers a free-orbit representative. -/
private def readFree (F : Diagram G) (n : SimplexCategoryᵒᵖ) :
    Spec.Coend F n → (F.obj (op (free G))).obj n :=
  Quot.lift (fun p => (F.map (probe (A := p.1) p.2.1).op).app n p.2.2) (by
    intro _ _ h
    cases h with
    | @arrow A B a x v =>
      have he : probe (A := B) (a.val x) = probe (A := A) x ≫ a :=
        Subtype.ext (funext fun q => (a.property _ x).symm)
      dsimp only
      rw [he]
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (F.map_comp a.op (probe (A := A) x).op) n) v)

private lemma readFree_left (F : Diagram G) (n : SimplexCategoryᵒᵖ)
    (z : Spec.Coend F n) :
    pair F (free G) (base ⊥) (readFree F n z) = z := by
  refine Quot.inductionOn z ?_
  rintro ⟨A,x,v⟩
  have e := pair_relation F (probe (A := A) x) (base ⊥) v
  rw [show (probe (A := A) x).val (base ⊥) = x from one_smul G x] at e
  exact e.symm

private lemma monoL {F D : Diagram G} {f : F ⟶ D} (hf : Mono f) :
    Mono ((L G).map f).hom := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  have h := (mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app _).mp
    ((NatTrans.mono_iff_mono_app _).mp hf (op (free G))) n)
  have natural (z : Spec.Coend F n) :
      (f.app (op (free G))).app n (readFree F n z) =
        readFree D n (((L G).map f).hom.app n z) := by
    refine Quot.inductionOn z ?_
    rintro ⟨A,x,v⟩
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (f.naturality (probe (A := A) x).op) n) v
  intro x y e
  have he := h ((natural x).trans ((congrArg (readFree D n) e).trans (natural y).symm))
  exact (readFree_left F n x).symm.trans
    ((congrArg (pair F (free G) (base ⊥)) he).trans (readFree_left F n y))

private abbrev η (G : Type u) [Group G] := (orbitAdj G).unit

/- Uncurrying the fixed-cell comparison evaluates each arrow at its coset.
   The identity arrow supplies an inverse on each summand. -/
private lemma familyUnit {I : Type u} (H : I → Orbit G) (V : I → SSet.{u}) :
    IsIso ((η G).app (diagrams H V)) := by
  let f := uncurryOrbit (cellIso H V).hom
  have hf : IsIso f.hom := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro n
    rw [isIso_iff_bijective]
    let back : Raw H V n → Spec.Coend (diagrams H V) n :=
      fun x => pair (diagrams H V) (H x.1) x.2.1 ⟨x.1,𝟙 _,x.2.2⟩
    apply Function.bijective_iff_has_inverse.mpr
    refine ⟨back, ?_, fun _ => rfl⟩
    intro z
    refine Quot.inductionOn z ?_
    rintro ⟨B,x,i,a,v⟩
    exact pair_relation (diagrams H V) a x ⟨i,𝟙 _,v⟩
  have he : IsIso ((η G).app (diagrams H V) ≫ (Phi G).map f) :=
    (cellIso H V).isIso_hom
  exact IsIso.of_isIso_comp_right _ ((Phi G).map f)

private lemma emptyUnit (F : Diagram G) (h : ∀ A n, IsEmpty ((F.obj A).obj n)) :
    IsIso ((η G).app F) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro A
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  rw [isIso_iff_bijective]
  refine ⟨fun x => ((h A n).false x).elim, fun y => ?_⟩
  exfalso
  refine Quot.inductionOn (y.val (base A.unop.subgroup)) ?_
  rintro ⟨B,x,v⟩
  exact (h (op B) n).false v

section
variable {C : Type (u+1)} [Category.{u} C] {U T : C ⥤ SSet.{u}} (α : U ⟶ T)

private lemma pushUnit {A B X Y : C} {i : A ⟶ B} {a : A ⟶ X} {b : B ⟶ Y} {j : X ⟶ Y}
    (p : IsPushout (U.map i) (U.map a) (U.map b) (U.map j))
    (q : IsPushout (T.map i) (T.map a) (T.map b) (T.map j))
    (ha : IsIso (α.app A)) (hb : IsIso (α.app B)) (hx : IsIso (α.app X)) :
    IsIso (α.app Y) := by
  have q' : IsPushout (U.map i) (U.map a) (α.app B ≫ T.map b) (α.app X ≫ T.map j) :=
    q.of_iso' (asIso (α.app A)) (asIso (α.app B)) (asIso (α.app X)) (Iso.refl _)
      (α.naturality i).symm (α.naturality a).symm (by simp) (by simp)
  have e : α.app Y = (p.isoIsPushout _ _ q').hom := by
    apply p.hom_ext
    · exact (α.naturality b).trans (p.inl_isoIsPushout_hom _ _ q').symm
    · exact (α.naturality j).trans (p.inr_isoIsPushout_hom _ _ q').symm
  rw [e]
  infer_instance

private lemma unionUnit {J : Type v} [SmallCategory J] (D : J ⥤ C) (c : Cocone D)
    (p : IsColimit (U.mapCocone c)) (q : IsColimit (T.mapCocone c))
    (h : ∀ i, IsIso (α.app (D.obj i))) : IsIso (α.app c.pt) := by
  let e : D ⋙ U ≅ D ⋙ T := NatIso.ofComponents (fun i => asIso (α.app (D.obj i)))
    (fun f => α.naturality (D.map f))
  let q' := (IsColimit.precomposeHomEquiv e _).symm q
  have eq : α.app c.pt = (p.coconePointUniqueUpToIso q').hom := by
    apply p.hom_ext
    intro i
    exact (α.naturality (c.ι.app i)).trans (p.comp_coconePointUniqueUpToIso_hom q' i).symm
  rw [eq]
  infer_instance
end

private abbrev testedUnit (K : Orbit G) : atOrbit K ⟶ L G ⋙ test K :=
  Functor.whiskerRight (η G) (atOrbit K)

private lemma goodApp {F : Diagram G} (h : IsIso ((η G).app F)) (K : Orbit G) :
    IsIso ((testedUnit K).app F) :=
  (NatTrans.isIso_iff_isIso_app _).mp h (op K)

private lemma stepUnit {A B X Y : Diagram G} {i : A ⟶ B} {a : A ⟶ X}
    {b : B ⟶ Y} {j : X ⟶ Y} (p : IsPushout i a b j) (hi : Mono i)
    (ha : IsIso ((η G).app A)) (hb : IsIso ((η G).app B)) (hx : IsIso ((η G).app X)) :
    IsIso ((η G).app Y) := by
  let : PreservesColimitsOfSize.{0,0} (L G) := (orbitAdj G).leftAdjoint_preservesColimits
  rw [NatTrans.isIso_iff_isIso_app]
  intro Z
  let K := Z.unop
  have q := ((preservesAttachments.{u,u} K).1 _ _ _ _ (monoL hi) (p.map (L G))).2.2.2
  exact pushUnit (testedUnit K) (i := i) (a := a) (b := b) (j := j)
    (p.map (atOrbit K)) q (goodApp ha K) (goodApp hb K) (goodApp hx K)

private lemma limitUnit {J : Type v} [SmallCategory J] [IsFiltered J]
    [HasColimitsOfShape J (Type u)] (D : J ⥤ Diagram G) (c : Cocone D) (hc : IsColimit c)
    (hm : ∀ {i j} (f : i ⟶ j), Mono (D.map f))
    (h : ∀ i, IsIso ((η G).app (D.obj i))) : IsIso ((η G).app c.pt) := by
  let : PreservesColimitsOfSize.{v,v} (L G) := (orbitAdj G).leftAdjoint_preservesColimits
  rw [NatTrans.isIso_iff_isIso_app]
  intro Z
  let K := Z.unop
  obtain ⟨q⟩ := ((preservesAttachments.{u,v} K).2.1 (D ⋙ L G) ((L G).mapCocone c)
    (fun f => monoL (hm f)) (isColimitOfPreserves (L G) hc)).2
  exact unionUnit (testedUnit K) D c (isColimitOfPreserves (atOrbit K) hc) q
    (fun i => goodApp (h i) K)

theorem unitIsoOfCellular {F : Diagram G} (h : Cellular.{u,v} F) :
    IsIso ((orbitAdj G).unit.app F) := by
  induction h with
  | empty F h => exact emptyUnit F h
  | iso e _ ih =>
    have he := (orbitAdj G).unit.naturality e.hom
    have : IsIso ((𝟭 (Diagram G)).map e.hom ≫ (orbitAdj G).unit.app _) := by
      rw [he]
      infer_instance
    exact IsIso.of_isIso_comp_left ((𝟭 (Diagram G)).map e.hom) _
  | step H d a b j p _ ih =>
    exact stepUnit p (fixedCells H (fun i => (SSet.boundary (d i)).ι)
      (fun _ => inferInstance)).2.1 (familyUnit H _) (familyUnit H _) ih
  | limit D c hc hm _ ih => exact limitUnit D c hc hm ih

theorem cellularRealization : realization.{u,v} := by
  refine ⟨coendAdjunction, tensorComparison, ?_⟩
  intro G _ _
  exact ⟨orbitAdj G, by intros; rfl, fun _ h => unitIsoOfCellular h⟩

end JointTopology.Homotopy.Equivariant.Simplicial.Cells
