import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.RealizedSphere
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.RealizationHomotopy
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.BasedTests
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.HomologicalBarFiber
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
namespace JointFoundations.FND08
open Specs.JointFoundations.FND08 (CubeSphere prismMap)
open P202Specs.Topology (UnitCube CubeBoundary rawHigherMap)
open KTheoryFoundations.HomologicalBarFiber
open private simplexCube simplexBoundaryCube_range from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.HomologicalBarFiber
universe u
set_option backward.isDefEq.respectTransparency false

theorem singularComponents : Specs.JointFoundations.FND08.singularComponents.{u} :=
  ⟨fun _ => TopCat.zerothHomotopyEquiv.symm, fun _ _ => rfl, fun _ _ => rfl⟩

variable {n : ℕ} {T U : TopCat.{u}}
  (c : |(Δ[n+1] : SSet.{u})| ≃ₜ UnitCube (n+1))
  (hc : Set.range (c ∘ Realization.map (BoundaryInclusion (n+1))) = CubeBoundary (n+1))

include hc in
private theorem quotientSphere :
    ∃ e : |SimplexSphere.{u} n| ≃ₜ CubeSphere (n+1),
      (∀ z, e (Realization.map (sphereProjection n) z) = Quot.mk _ (c z)) ∧
      ∀ z, e (Realization.map (spherePoint n) z) = Quot.mk _ 0 := by
  have sq : IsPushout (BoundaryInclusion (n+1)) (collapseBoundary n)
      (sphereProjection.{u} n) (spherePoint n) := IsPushout.of_hasPushout _ _
  have P := Realization.map_isPushout sq
  let Q := TopCat.of (ULift.{u} (CubeSphere (n+1)))
  let q : UnitCube (n+1) → CubeSphere (n+1) := Quot.mk _
  let l : |(Δ[n+1] : SSet.{u})| ⟶ Q :=
    TopCat.ofHom ⟨fun z => ULift.up (q (c z)),
      continuous_uliftUp.comp (continuous_quot_mk.comp c.continuous)⟩
  let r : |(Δ[0] : SSet.{u})| ⟶ Q := TopCat.const (ULift.up (q 0))
  have zero : (0 : UnitCube (n+1)) ∈ CubeBoundary (n+1) := ⟨0, Or.inl rfl⟩
  have w : Realization.map (BoundaryInclusion (n+1)) ≫ l =
      Realization.map (collapseBoundary n) ≫ r := by
    ext z
    change q (c (Realization.map (BoundaryInclusion (n+1)) z)) = q 0
    apply Quot.sound
    exact ⟨by rw [← hc]; exact ⟨z,rfl⟩, zero⟩
  let F := P.desc l r w
  let g := fun x => Realization.map (sphereProjection n) (c.symm x)
  have bd (x) (hx : x ∈ CubeBoundary (n+1)) (z : |(Δ[0] : SSet.{u})|) :
      g x = Realization.map (spherePoint n) z := by
    rw [← hc] at hx
    obtain ⟨a, rfl⟩ := hx
    unfold g
    rw [Function.comp_apply, c.symm_apply_apply]
    exact (ConcreteCategory.congr_hom P.w a).trans
      (congrArg (Realization.map (spherePoint n)) (Subsingleton.elim _ _))
  let G : CubeSphere (n+1) → |SimplexSphere.{u} n| :=
    Quot.lift g (fun x y h => (bd x h.1 default).trans (bd y h.2 default).symm)
  have cg : Continuous G := continuous_quot_lift _
    ((Realization.map (sphereProjection n)).hom.continuous.comp c.symm.continuous)
  let R : Q ⟶ |SimplexSphere.{u} n| :=
    TopCat.ofHom ⟨fun z => G z.down, cg.comp continuous_uliftDown⟩
  have fg : F ≫ R = 𝟙 _ := by
    apply P.hom_ext
    · unfold F
      rw [← Category.assoc, P.inl_desc, Category.comp_id]
      ext z
      change Realization.map (sphereProjection n) (c.symm (c z)) = _
      rw [c.symm_apply_apply]
    · unfold F
      rw [← Category.assoc, P.inr_desc, Category.comp_id]
      ext z
      exact bd 0 zero z
  have hl (z) : (F (Realization.map (sphereProjection n) z)).down = q (c z) :=
    congrArg ULift.down (ConcreteCategory.congr_hom (P.inl_desc l r w) z)
  refine ⟨{ toFun := fun z => (F z).down
            invFun := G
            left_inv := fun z => ConcreteCategory.congr_hom fg z
            right_inv := ?_
            continuous_toFun := continuous_uliftDown.comp F.hom.continuous
            continuous_invFun := cg }, hl, fun z =>
              congrArg ULift.down (ConcreteCategory.congr_hom (P.inr_desc l r w) z)⟩
  intro y
  induction y using Quot.inductionOn with
  | _ x => exact (hl (c.symm x)).trans (congrArg q (c.apply_symm_apply x))

private abbrev adj {X : SSet.{u}} (a : X ⟶ Singular.obj T) : |X| ⟶ T :=
  (sSetTopAdj.homEquiv X T).symm a

private lemma adj_const (X : SSet.{u}) (t : T) :
    adj (X := X) (SSet.const (TopCat.toSSetObj₀Equiv.symm t)) = TopCat.const t := by
  apply (sSetTopAdj.homEquiv X T).injective
  unfold adj
  rw [Equiv.apply_symm_apply, Adjunction.homEquiv_unit, TopCat.toSSet_map_const, SSet.comp_const]

private lemma adj_comp {X Y : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Singular.obj T) :
    adj (f ≫ g) = Realization.map f ≫ adj g :=
  sSetTopAdj.homEquiv_naturality_left_symm _ _

variable {t : T}

private lemma adj_boundary (a : BasedRepresentative (TopCat.toSSetObj₀Equiv.symm t) n) :
    Realization.map (BoundaryInclusion (n+1)) ≫ adj a.val = TopCat.const t := by
  rw [← adj_comp, a.property, adj_const]

private def loopOf (hc : Set.range (c ∘ Realization.map (BoundaryInclusion (n+1))) =
    CubeBoundary (n+1)) (a : BasedRepresentative (TopCat.toSSetObj₀Equiv.symm t) n) : GenLoop (Fin (n+1)) T t :=
  ⟨(adj a.val).hom.comp (c.symm : C(_, _)), by
    intro x hx
    change x ∈ CubeBoundary (n+1) at hx
    rw [← hc] at hx
    obtain ⟨z,rfl⟩ := hx
    change adj a.val (c.symm (c _)) = _
    rw [c.symm_apply_apply]
    exact ConcreteCategory.congr_hom (adj_boundary a) z⟩

private lemma loop_apply (a : BasedRepresentative (TopCat.toSSetObj₀Equiv.symm t) n) (z) :
    loopOf c hc a (c z) = adj a.val z := by
  change adj a.val (c.symm (c z)) = _
  rw [c.symm_apply_apply]

private lemma loop_surj : Function.Surjective (loopOf c hc (t := t)) := by
  intro b
  let g : |(Δ[n+1] : SSet.{u})| ⟶ T := TopCat.ofHom (b.val.comp (c : C(_, _)))
  let a := (sSetTopAdj.homEquiv _ _) g
  have ha : adj a = g := Equiv.symm_apply_apply _ _
  have h : BoundaryInclusion (n+1) ≫ a = SSet.const (TopCat.toSSetObj₀Equiv.symm t) := by
    apply (sSetTopAdj.homEquiv _ _).symm.injective
    change adj _ = adj _
    rw [adj_comp, ha, adj_const]
    ext z
    exact b.property _ (by change _ ∈ CubeBoundary (n+1); rw [← hc]; exact ⟨z,rfl⟩)
  refine ⟨⟨a,h⟩, ?_⟩
  apply GenLoop.ext
  intro x
  obtain ⟨z,rfl⟩ := c.surjective x
  rw [loop_apply]
  exact ConcreteCategory.congr_hom ha z

private lemma prism_iff (a b : BasedRepresentative (TopCat.toSSetObj₀Equiv.symm t) n) :
    BasedElementaryHomotopy (TopCat.toSSetObj₀Equiv.symm t) a b ↔
      ∃ k : |(Δ[n+1] : SSet.{u})| ⊗ TopCat.I ⟶ T,
        TopCat.ι₀ ≫ k = adj a.val ∧ TopCat.ι₁ ≫ k = adj b.val ∧
        Realization.map (BoundaryInclusion (n+1)) ▷ TopCat.I ≫ k = TopCat.const t := by
  let X : SSet.{u} := Δ[n+1]
  let i := BoundaryInclusion.{u} (n+1)
  have := prismHomeomorphism.1 X
  have := prismHomeomorphism.1 (∂Δ[n+1] : SSet.{u})
  have aux (H : X ⊗ Δ[1] ⟶ Singular.obj T) (k : |X| ⊗ TopCat.I ⟶ T)
      (hk : adj H = prismMap X ≫ k) :
      (SSet.ι₀ ≫ H = a.val ∧ SSet.ι₁ ≫ H = b.val ∧ i ▷ Δ[1] ≫ H = SSet.const (TopCat.toSSetObj₀Equiv.symm t)) ↔
      (TopCat.ι₀ ≫ k = adj a.val ∧ TopCat.ι₁ ≫ k = adj b.val ∧
        Realization.map i ▷ TopCat.I ≫ k = TopCat.const t) := by
    have eq {Y : SSet.{u}} (f g : Y ⟶ Singular.obj T) : f = g ↔ adj f = adj g :=
      (sSetTopAdj.homEquiv Y T).symm.injective.eq_iff.symm
    rw [eq (SSet.ι₀ ≫ H), eq (SSet.ι₁ ≫ H), eq (i ▷ Δ[1] ≫ H),
      adj_comp, adj_comp, adj_comp, adj_const, hk,
      ← Category.assoc, prism_end₀, ← Category.assoc, prism_end₁,
      ← Category.assoc, prism_natural, Category.assoc]
    have cancel : ∀ g : |(∂Δ[n+1] : SSet.{u})| ⊗ TopCat.I ⟶ T,
        prismMap _ ≫ g = TopCat.const t ↔ g = TopCat.const t := by
      intro g
      change prismMap _ ≫ g = prismMap _ ≫ TopCat.const t ↔ _
      exact cancel_epi _
    rw [cancel]
  change (∃ H, SSet.ι₀ ≫ H = a.val ∧ SSet.ι₁ ≫ H = b.val ∧
    i ▷ Δ[1] ≫ H = fst _ _ ≫ BoundaryInclusion (n+1) ≫ a.val) ↔ _
  rw [a.property, SSet.comp_const]
  constructor
  · rintro ⟨H,h⟩
    exact ⟨inv (prismMap X) ≫ adj H, (aux H _ (by rw [IsIso.hom_inv_id_assoc])).mp h⟩
  · rintro ⟨k,h⟩
    exact ⟨_, (aux ((sSetTopAdj.homEquiv _ _) (prismMap X ≫ k)) k
      (Equiv.symm_apply_apply _ _)).mpr h⟩

private lemma elementary_iff (a b : BasedRepresentative (TopCat.toSSetObj₀Equiv.symm t) n) :
    BasedElementaryHomotopy (TopCat.toSSetObj₀Equiv.symm t) a b ↔
      GenLoop.Homotopic (loopOf c hc a) (loopOf c hc b) := by
  rw [prism_iff]
  constructor
  · rintro ⟨k,h₀,h₁,hb⟩
    refine ⟨{ toFun := fun p => k (c.symm p.2, TopCat.I.homeomorph.symm p.1)
              continuous_toFun := k.hom.continuous.comp
                ((c.symm.continuous.comp continuous_snd).prodMk
                  (TopCat.I.homeomorph.symm.continuous.comp continuous_fst))
              map_zero_left := fun x => ConcreteCategory.congr_hom h₀ (c.symm x)
              map_one_left := fun x => ConcreteCategory.congr_hom h₁ (c.symm x)
              prop' := ?_ }⟩
    intro s x hx
    change k (c.symm x, TopCat.I.homeomorph.symm s) = loopOf c hc a x
    rw [GenLoop.boundary _ _ hx]
    change x ∈ CubeBoundary (n+1) at hx
    rw [← hc] at hx
    obtain ⟨z,rfl⟩ := hx
    rw [Function.comp_apply, c.symm_apply_apply]
    exact ConcreteCategory.congr_hom hb (z, TopCat.I.homeomorph.symm s)
  · rintro ⟨H⟩
    let k : |(Δ[n+1] : SSet.{u})| ⊗ TopCat.I ⟶ T :=
      TopCat.ofHom ⟨fun p => H (TopCat.I.homeomorph p.2, c p.1),
        H.continuous.comp ((TopCat.I.homeomorph.continuous.comp continuous_snd).prodMk
          (c.continuous.comp continuous_fst))⟩
    refine ⟨k, ?_, ?_, ?_⟩
    · ext z
      exact (H.apply_zero (c z)).trans (loop_apply c hc a z)
    · ext z
      exact (H.apply_one (c z)).trans (loop_apply c hc b z)
    · apply ConcreteCategory.hom_ext
      rintro ⟨z,s⟩
      have hz : c (Realization.map (BoundaryInclusion (n+1)) z) ∈ CubeBoundary (n+1) := by
        rw [← hc]
        exact ⟨z,rfl⟩
      exact (H.eq_fst (TopCat.I.homeomorph s) hz).trans ((loopOf c hc a).property _ hz)

private lemma descendEquiv {A B C : Type*} (f : A → B) (g : A → C)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (he : ∀ a b, f a = f b ↔ g a = g b) :
    ∃ e : B ≃ C, ∀ a, e (f a) = g a := by
  obtain ⟨r,hr⟩ := hf.hasRightInverse
  obtain ⟨s,hs⟩ := hg.hasRightInverse
  exact ⟨{ toFun := g ∘ r
           invFun := f ∘ s
           left_inv := fun b => ((he _ _).mpr (hs (g (r b)))).trans (hr b)
           right_inv := fun y => ((he _ _).mp (hr (f (s y)))).trans (hs y) },
         fun a => (he _ _).mp (hr (f a))⟩

private lemma singularEquiv (T : TopCat.{u}) (t : T) :
    ∃ e : BasedClasses (TopCat.toSSetObj₀Equiv.symm t) (n+1) ≃ HomotopyGroup (Fin (n+1)) T t,
      ∀ a : BasedRepresentative (TopCat.toSSetObj₀Equiv.symm t) n,
        e (basedClass _ a) = ⟦loopOf c hc a⟧ := by
  apply descendEquiv (basedClass (TopCat.toSSetObj₀Equiv.symm t) (n := n))
    (fun a => (⟦loopOf c hc a⟧ : HomotopyGroup (Fin (n+1)) T t))
    (basedClass_surjective _ _)
  · intro y
    induction y using Quotient.inductionOn with
    | _ b =>
      obtain ⟨a,rfl⟩ := loop_surj c hc b
      exact ⟨a,rfl⟩
  intro a b
  rw [basedClass_eq_iff]
  constructor
  · intro h
    induction h with
    | rel x y h => exact Quotient.sound ((elementary_iff c hc x y).mp h)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ij => exact ih.trans ij
  · intro h
    exact .rel _ _ ((elementary_iff c hc a b).mpr (Quotient.exact h))

private lemma loop_post (f : T ⟶ U) (a : BasedRepresentative (TopCat.toSSetObj₀Equiv.symm t) n) :
    loopOf c hc (postRepresentative (TopCat.toSSetObj₀Equiv.symm t) (w := TopCat.toSSetObj₀Equiv.symm (f t)) (Singular.map f) rfl a) =
      MapBasedCube f (n+1) t (loopOf c hc a) := by
  apply GenLoop.ext
  intro x
  exact ConcreteCategory.congr_hom
    (sSetTopAdj.homEquiv_naturality_right_symm a.val f) (c.symm x)

theorem realizedSphere : Specs.JointFoundations.FND08.realizedSphere.{u} := by
  intro n
  let c := simplexCube.{u} (n+1)
  have hc : Set.range (c ∘ Realization.map (BoundaryInclusion (n+1))) = CubeBoundary (n+1) :=
    simplexBoundaryCube_range.{u} (n+1)
  choose E hE using singularEquiv c hc
  refine ⟨c,hc,quotientSphere c hc,E,fun T t a =>
    ⟨loopOf c hc a, loop_apply c hc a, hE T t a⟩, ?_, ?_⟩
  · intro T t
    change E T t (basedPoint (TopCat.toSSetObj₀Equiv.symm t) (n+1)) = ⟦GenLoop.const⟧
    rw [← basedClass_const, hE]
    have eq : loopOf c hc (t := t) ⟨SSet.const (TopCat.toSSetObj₀Equiv.symm t),rfl⟩ = GenLoop.const := by
      apply GenLoop.ext
      intro x
      exact ConcreteCategory.congr_hom (adj_const _ t) (c.symm x)
    rw [eq]
  · intro T U f t x
    obtain ⟨a,rfl⟩ := basedClass_surjective (TopCat.toSSetObj₀Equiv.symm t) n x
    change E U (f t) (basedMap (TopCat.toSSetObj₀Equiv.symm t) (w := TopCat.toSSetObj₀Equiv.symm (f t)) (Singular.map f) rfl (n+1) (basedClass _ a)) = _
    rw [basedMap_class, hE, hE, loop_post]
    rfl

end JointFoundations.FND08
