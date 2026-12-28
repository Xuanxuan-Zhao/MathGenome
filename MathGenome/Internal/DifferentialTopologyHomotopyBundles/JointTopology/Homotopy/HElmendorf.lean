import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HElmendorf
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_24
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_25
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HWeakLaws

noncomputable section
open CategoryTheory Limits HomotopicalAlgebra Opposite
universe u
namespace JointTopology.Homotopy.Equivariant.Simplicial
open Cells
variable {G : Type u} [Group G]

namespace Cells
variable {I : Type u} (H : I → Orbit G) (V : I → SSet.{u})

private def tensorCofan : Cofan (fun i => (diagramTensor (H i)).obj (V i)) :=
  Cofan.mk (diagrams H V) (fun i => {
    app _ := {
      app _ := ↾fun p => ⟨i,p⟩
      naturality _ _ _ := rfl }
    naturality _ _ _ := rfl })

private def tensorDesc (s : Cofan (fun i => (diagramTensor (H i)).obj (V i))) :
    diagrams H V ⟶ s.pt where
  app A := {
    app n := ↾fun p => ((s.inj p.1).app A).app n p.2
    naturality n m t := by
      apply ConcreteCategory.hom_ext
      rintro ⟨i,p⟩
      exact ((s.inj i).app A).naturality_apply t p }
  naturality A B a := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    rintro ⟨i,p⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app ((s.inj i).naturality a) n) p

private def tensorColimit : IsColimit (tensorCofan H V) := by
  refine Cofan.IsColimit.mk _ (tensorDesc H V) (fun _ _ => rfl) ?_
  intro s m h
  apply NatTrans.ext
  funext A
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨i,p⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app (h i) A) n) p

private abbrev generator (k : Orbit G × ℕ) :=
  (diagramTensor k.1).map (SSet.boundary k.2).ι

private lemma step {X Y : Diagram G} (j : X ⟶ Y)
    (c : AttachCells.{u} generator j) (h : Cellular.{u,0} X) :
    Cellular.{u,0} Y ∧ Mono j := by
  let H := fun i => (c.π i).1
  let d := fun i => (c.π i).2
  let V := fun i => (SSet.boundary (d i) : SSet.{u})
  let W := fun i => (SSet.stdSimplex.obj (SimplexCategory.mk (d i)) : SSet.{u})
  let e := c.isColimit₁.coconePointUniqueUpToIso (tensorColimit H V)
  let f := c.isColimit₂.coconePointUniqueUpToIso (tensorColimit H W)
  let m : (tensorCofan H V).pt ⟶ (tensorCofan H W).pt := attachDiagram H (fun i => (SSet.boundary (d i)).ι)
  have p : IsPushout m (e.inv ≫ c.g₁) (f.inv ≫ c.g₂) j := by
    refine c.isPushout.flip.of_iso e f (Iso.refl _) (Iso.refl _) ?_ (by simp) (by simp) (by simp)
    apply Cofan.IsColimit.hom_ext c.isColimit₁
    intro i
    have he : c.cofan₁.inj i ≫ e.hom = (tensorCofan H V).inj i :=
      c.isColimit₁.fac _ ⟨i⟩
    have hf : c.cofan₂.inj i ≫ f.hom = (tensorCofan H W).inj i :=
      c.isColimit₂.fac _ ⟨i⟩
    rw [← Category.assoc, c.hm, Category.assoc, hf, ← Category.assoc, he]
    rfl
  have hm : Mono m := (fixedCells H (fun i => (SSet.boundary (d i)).ι)
    (fun _ => inferInstance)).2.1
  exact ⟨.step H d _ _ j p h,
    ((preservesAttachments.{u,0} (⟨⊥⟩ : Orbit G)).2.2.1 m _ _ j hm p).1⟩

theorem cellularOfDiagramCellular {F : Diagram G} (h : Spec.diagramCellular F) :
    Cellular.{u,0} F := by
  obtain ⟨t⟩ := h
  have h0 : Cellular.{u,0} (t.F.obj 0) := by
    let E : Diagram G := (Functor.const _).obj
      ((Functor.const SimplexCategoryᵒᵖ).obj (PEmpty.{u+1} : Type u))
    let f : t.F.obj 0 ⟶ E := t.isoBot.hom ≫ initial.to E
    exact .empty _ (fun A n => ⟨fun x => PEmpty.elim (((f.app A).app n) x)⟩)
  have hs (i : ℕ) (hi : Cellular.{u,0} (t.F.obj i)) :
      Cellular.{u,0} (t.F.obj (i+1)) ∧ Mono (t.F.map (homOfLE (Nat.le_succ i))) := by
    obtain ⟨c⟩ := (nonempty_attachCells_iff.{u} (generator (G := G)) _).mpr
      (t.map_mem i (not_isMax i))
    exact step _ c hi
  have hc (i : ℕ) : Cellular.{u,0} (t.F.obj i) :=
    Nat.rec h0 (fun i hi => (hs i hi).1) i
  refine .limit t.F _ t.isColimit ?_ hc
  intro i j a
  suffices ∀ (k : ℕ) (p : i ≤ k), Mono (t.F.map (homOfLE p)) by
    exact this j (leOfHom a)
  intro k p
  induction p with
  | refl => change Mono (t.F.map (𝟙 i)); rw [t.F.map_id]; infer_instance
  | @step k p ih =>
    rw [show homOfLE (Nat.le.step p) = homOfLE p ≫ homOfLE (Nat.le_succ k) from
      Subsingleton.elim _ _, Functor.map_comp]
    have := (hs k (hc k)).2
    infer_instance
end Cells

private lemma weakIso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] :
    realizationWeak f := by
  let g := SSet.toTop.map f
  apply HWeakLaws.ofHomotopyInverse
  refine ⟨(inv g).hom, ?_, ?_⟩
  · change ((inv g).hom.comp g.hom).Homotopic _
    rw [← TopCat.hom_comp, IsIso.hom_inv_id, TopCat.hom_id]
  · change (g.hom.comp (inv g).hom).Homotopic _
    rw [← TopCat.hom_comp, IsIso.inv_hom_id, TopCat.hom_id]

private lemma weakComp {F D E : Diagram G} {f : F ⟶ D} {g : D ⟶ E}
    (hf : objectwiseWeak f) (hg : objectwiseWeak g) : objectwiseWeak (f ≫ g) := by
  intro A
  unfold Spec.realizationWeak
  rw [NatTrans.comp_app, Functor.map_comp, TopCat.hom_comp]
  exact (HWeakLaws.twoOfThree _ _).1 (hf A) (hg A)

private lemma weakCancel {F D E : Diagram G} {f : F ⟶ D} {g : D ⟶ E}
    (hg : objectwiseWeak g) (h : objectwiseWeak (f ≫ g)) : objectwiseWeak f := by
  intro A
  have ha := h A
  unfold Spec.realizationWeak at ha
  rw [NatTrans.comp_app, Functor.map_comp, TopCat.hom_comp] at ha
  exact (HWeakLaws.twoOfThree _ _).2.1 (hg A) ha

theorem elmendorfComparison : Spec.elmendorfComparison.{u} := by
  intro G _ _
  obtain ⟨Q,q,hq⟩ := cellReplacement G
  let adj := orbitAdj G
  have hu (F : Diagram G) : IsIso (adj.unit.app (Q.obj F)) :=
    unitIsoOfCellular (cellularOfDiagramCellular (hq F).1)
  let e : Q ≅ (Q ⋙ L G) ⋙ Phi G :=
    NatIso.ofComponents (fun F => asIso (adj.unit.app (Q.obj F)))
      (fun f => adj.unit.naturality (Q.map f))
  let r := e.inv ≫ q
  have hr (F : Diagram G) : objectwiseWeak (r.app F) := by
    apply weakComp (f := e.inv.app F) (g := q.app F) _ (hq F).2.2
    intro A
    exact weakIso _
  let s : Phi G ⋙ (Q ⋙ L G) ⟶ 𝟭 (GSSet G) := {
    app X := (adj.homEquiv _ X).symm (q.app ((Phi G).obj X))
    naturality X Y f := by
      exact adj.homEquiv_naturality_right_square (Q.map ((Phi G).map f))
        (q.app ((Phi G).obj Y)) (q.app ((Phi G).obj X)) f (q.naturality ((Phi G).map f)) }
  refine ⟨Q,q,adj,e,r,s,fun F => ⟨(hq F).1,(hq F).2.2⟩, by intros; rfl,
    fun F => ⟨rfl,rfl,hr F⟩, ?_, ?_⟩
  · intro X
    let F := (Phi G).obj X
    have hs : adj.homEquiv _ X (s.app X) = q.app F := Equiv.apply_symm_apply _ _
    have he : (Phi G).map (s.app X) = r.app F := by
      apply (cancel_epi (e.hom.app F)).mp
      change adj.unit.app (Q.obj F) ≫ (Phi G).map (s.app X) =
        e.hom.app F ≫ e.inv.app F ≫ q.app F
      rw [Iso.hom_inv_id_app_assoc]
      exact hs
    refine ⟨hs,he,?_⟩
    change objectwiseWeak ((Phi G).map (s.app X))
    rw [he]
    exact hr F
  · intro F D f hf
    change objectwiseWeak (((Q ⋙ L G) ⋙ Phi G).map f)
    apply weakCancel (hr D)
    rw [r.naturality f]
    exact weakComp (hr F) hf

end JointTopology.Homotopy.Equivariant.Simplicial
