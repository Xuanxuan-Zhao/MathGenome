import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCylinder
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HPrism
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HReplacements

noncomputable section
set_option linter.unusedSectionVars false
open scoped unitInterval
open Topology
universe u v
namespace JointTopology.Homotopy.HCylinder
open HCG HCGMaps HReplacements

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [Generated X] [Generated Y] (f : C(X,Y))

private theorem genQuot {A : Type u} [TopologicalSpace A] [Generated A]
    (r : A → A → Prop) : Generated (Quot r) :=
  uCompactlyGeneratedSpace_of_coinduced continuous_quot_mk rfl

private theorem genCyl : Generated (cylinder f) := genQuot _

private theorem points : Continuous (fun z : X × I => cylinderPoint f (forgetK.symm z)) :=
  continuous_quot_mk.comp (continuous_inl.comp (HCGMaps.product X I))

private theorem start : Continuous (cylinderIn f) :=
  (points f).comp (continuous_id.prodMk continuous_const)

private theorem target : Continuous (cylinderTarget f) :=
  continuous_quot_mk.comp continuous_inr

private theorem proj : Continuous (cylinderProj f) :=
  continuous_quot_lift _ (continuous_sum_dom.mpr
    ⟨f.continuous.comp forgetContinuous.fst, continuous_id⟩)

private theorem glue (a : X) :
    cylinderPoint f (forgetK.symm (a,1)) = cylinderTarget f (f a) :=
  Quot.sound (HReplacements.Spec.Glue.identify a)

variable {Z : Type v} [TopologicalSpace Z]

private def descend (D : C((X × I) × I,Z)) (g : C(Y,Z))
    (e : ∀ a t, D ((a,1),t) = g (f a)) : C(cylinder f,C(I,Z)) := by
  let F : kProd X I ⊕ Y → C(I,Z) :=
    Sum.elim (fun z => D.curry (forgetK z)) (fun y => ContinuousMap.const I (g y))
  have hc : Continuous F := continuous_sum_dom.mpr
    ⟨D.curry.continuous.comp forgetContinuous,
      ContinuousMap.continuous_of_continuous_uncurry _ (g.continuous.comp continuous_fst)⟩
  refine ⟨Quot.lift F ?_, continuous_quot_lift _ hc⟩
  intro p q h
  cases h with
  | identify a => exact ContinuousMap.ext (e a)

private def run {A : Type u} [TopologicalSpace A] (d : C(A,C(I,Z))) : C(kProd A I,Z) :=
  ⟨_, d.uncurry.continuous.comp forgetContinuous⟩

private def patch (s : Set X) : Set (cylinder f) :=
  Quot.lift (Sum.elim (fun z : kProd X I => (forgetK z).1 ∈ s ∧ (forgetK z).2 ≠ 1)
    (fun _ => False)) (by
      intro p q h
      cases h
      exact propext ⟨fun h => h.2 rfl, False.elim⟩)

private theorem memPatch (s : Set X) (a : X) : cylinderIn f a ∈ patch f s ↔ a ∈ s :=
  ⟨fun h => h.1, fun h => ⟨h, zero_ne_one⟩⟩

private theorem embedding : IsEmbedding (cylinderIn f) := by
  constructor
  · rw [isInducing_iff]
    apply le_antisymm (continuous_iff_le_induced.mp (start f))
    intro s hs
    apply isOpen_induced_iff.mpr
    refine ⟨patch f s, ?_, Set.ext (memPatch f s)⟩
    apply isOpen_coinduced.mpr
    apply isOpen_sum_iff.mpr
    exact ⟨(hs.preimage forgetContinuous.fst).inter
      (isClosed_singleton.isOpen_compl.preimage forgetContinuous.snd), isOpen_empty⟩
  · intro a b h
    have ha := (memPatch f {a} a).mpr rfl
    rw [h] at ha
    exact ((memPatch f {a} b).mp ha : b = a).symm

private theorem slide :
    ∃ d : C(cylinder f,C(I,cylinder f)),
      (∀ z, d z 0 = z) ∧ (∀ z, d z 1 = cylinderTarget f (cylinderProj f z)) ∧
      (∀ b t, d (cylinderTarget f b) t = cylinderTarget f b) ∧
      ∀ a s t, d (cylinderPoint f (forgetK.symm (a,s))) t =
        cylinderPoint f (forgetK.symm (a,max s t)) := by
  let D : C((X × I) × I, cylinder f) :=
    ⟨fun p => cylinderPoint f (forgetK.symm (p.1.1, max p.1.2 p.2)),
      (points f).comp (continuous_fst.fst.prodMk (continuous_fst.snd.max continuous_snd))⟩
  have seam (a : X) (t : I) : D ((a,1),t) = cylinderTarget f (f a) := by
    change cylinderPoint f (forgetK.symm (a,max 1 t)) = _
    rw [max_eq_left (show t ≤ 1 from t.property.2)]
    exact glue f a
  refine ⟨descend f D ⟨_,target f⟩ seam, ?_, ?_, fun _ _ => rfl, fun _ _ _ => rfl⟩
  · rintro ⟨⟨a,s⟩ | b⟩
    · change cylinderPoint f (forgetK.symm (a,max s 0)) = _
      rw [max_eq_left (show 0 ≤ s from s.property.1)]
      rfl
    · rfl
  · rintro ⟨⟨a,s⟩ | b⟩
    · change cylinderPoint f (forgetK.symm (a,max s 1)) = _
      rw [max_eq_right (show s ≤ 1 from s.property.2)]
      exact glue f a
    · rfl

theorem reduced : Spec.reducedType.{u} := by
  intro A B _ _ _ _ x y g
  let := genCyl g.val
  have q : Continuous (reduceCylinder g) := continuous_quot_mk
  have base (s : I) : reduceCylinder g (cylinderPoint g.val (forgetK.symm (x,s))) =
      reducedTarget g y := Quot.sound ⟨⟨s,rfl⟩,rfl⟩
  obtain ⟨d,h0,h1,fix,track⟩ := slide g.val
  let F : cylinder g.val → C(I,reducedCylinder g) :=
    fun z => ⟨_, q.comp (d z).continuous⟩
  have hc : Continuous F :=
    ContinuousMap.continuous_of_continuous_uncurry _ (q.comp d.uncurry.continuous)
  let D : C(reducedCylinder g,C(I,reducedCylinder g)) := by
    refine ⟨Quot.lift F ?_, continuous_quot_lift _ hc⟩
    rintro _ _ ⟨⟨s,rfl⟩,rfl⟩
    ext t
    change reduceCylinder g (d (cylinderPoint g.val (forgetK.symm (x,s))) t) =
      reduceCylinder g (d (cylinderTarget g.val y) t)
    rw [track, fix]
    exact base _
  refine ⟨genQuot _, q.comp (start g.val), base 0, fun a => rfl,
    q.comp (target g.val), continuous_quot_lift _ (proj g.val), fun b => rfl,
    run D, ?_, ?_, ?_⟩
  · rintro ⟨z⟩
    exact congrArg (reduceCylinder g) (h0 z)
  · rintro ⟨z⟩
    exact congrArg (reduceCylinder g) (h1 z)
  · exact fun b t => congrArg (reduceCylinder g) (fix b t)

private def clip : ℝ → I := Set.projIcc 0 1 zero_le_one

private theorem clip_val (s : I) : clip (s : ℝ) = s :=
  Set.projIcc_of_mem zero_le_one s.property

/-- The signed coordinate s - t(1-s) parametrizes the left and bottom edges.
The right edge maps to their terminal point, where the prescribed data are constant. -/
private theorem extendSquare (g : C(cylinder f,Z)) (h : C(kProd X I,Z))
    (e : ∀ a, h (forgetK.symm (a,0)) = g (cylinderIn f a)) :
    ∃ D : C((X × I) × I,Z),
      (∀ a t, D ((a,1),t) = g (cylinderTarget f (f a))) ∧
      (∀ a s, D ((a,s),0) = g (cylinderPoint f (forgetK.symm (a,s)))) ∧
      ∀ a t, D ((a,0),t) = h (forgetK.symm (a,t)) := by
  let d : (X × I) × I → ℝ := fun p => (p.1.2 : ℝ) - p.2 * (1 - (p.1.2 : ℝ))
  have hd : Continuous d := by unfold d; fun_prop
  have hc : Continuous clip := continuous_projIcc
  let L : (X × I) × I → Z := fun p => h (forgetK.symm (p.1.1,clip (-d p)))
  let R : (X × I) × I → Z := fun p => g (cylinderPoint f (forgetK.symm (p.1.1,clip (d p))))
  have hl : Continuous L := (h.continuous.comp (HCGMaps.product X I)).comp
    (continuous_fst.fst.prodMk (hc.comp hd.neg))
  have hr : Continuous R := (g.continuous.comp (points f)).comp
    (continuous_fst.fst.prodMk (hc.comp hd))
  have cz : clip 0 = 0 := clip_val 0
  have agree (p) (hp : d p = 0) : L p = R p := by
    unfold L R
    rw [hp, neg_zero, cz]
    exact e _
  let D : C((X × I) × I,Z) :=
    ⟨_, hl.if_le hr hd (continuous_const (y := 0)) agree⟩
  have right (p) (hp : 0 ≤ d p) : D p = R p := by
    change (if d p ≤ 0 then L p else R p) = _
    split
    · exact agree p (le_antisymm ‹_› hp)
    · rfl
  refine ⟨D, ?_, ?_, ?_⟩
  · intro a t
    have ht : d ((a,1),t) = 1 := by simp [d]
    rw [right _ (by rw [ht]; exact zero_le_one)]
    unfold R
    rw [ht, show clip 1 = 1 from clip_val 1]
    exact congrArg g (glue f a)
  · intro a s
    have hs : d ((a,s),0) = s := by simp [d]
    rw [right _ (by rw [hs]; exact s.property.1)]
    unfold R
    rw [hs, clip_val]
  · intro a t
    have ht : d ((a,0),t) = -(t : ℝ) := by simp [d]
    change (if d ((a,0),t) ≤ 0 then L _ else R _) = _
    rw [ite_eq_left (by rw [ht]; exact neg_nonpos.mpr t.property.1)]
    unfold L
    rw [ht, neg_neg, clip_val]

private def liftHomeo {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    [Generated A] (e : A ≃ₜ B) : A ≃ₜ K B where
  toEquiv := e.toEquiv.trans forgetK.symm
  continuous_toFun := by
    change Continuous (forgetK.symm ∘ (e : A → B))
    exact liftContinuous (X := B) e.continuous
  continuous_invFun := e.symm.continuous.comp forgetContinuous

theorem factor : Spec.factorType.{u,v} := by
  intro A B _ _ _ _ g
  obtain ⟨d,h0,h1,fix,_⟩ := slide g
  refine ⟨⟨genCyl g, start g, ?_, ?_⟩, fun _ => rfl, target g, proj g,
    fun _ => rfl, run d, h0, h1, fix⟩
  · let e := (embedding g).toHomeomorph
    exact ⟨liftHomeo e, fun _ => rfl⟩
  · intro W _ _ G h e
    obtain ⟨D,seam,bottom,left⟩ := extendSquare g G h e
    refine ⟨run (descend g D ⟨_,G.continuous.comp (target g)⟩ seam), ?_, left⟩
    rintro ⟨⟨a,s⟩ | b⟩
    · exact bottom a s
    · rfl

end JointTopology.Homotopy.HCylinder
