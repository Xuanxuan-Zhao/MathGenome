import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_22
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HEquivLift
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCells

noncomputable section
open scoped unitInterval
universe u
namespace JointTopology.Homotopy.Equivariant
open Spec HEquivLift HReplacements HCG P202.Cellular P202.Topology
open CellularApproximation.Cylinder HomotopyExtension

variable {G X Y : Type u} [Group G] [Finite G]
  [TopologicalSpace X] [CompactlyGeneratedSpace X] [MulAction G X] [ContinuousConstSMul G X]
  [TopologicalSpace Y] [CompactlyGeneratedSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]

@[instance_reducible] private def cylAct (G X : Type u) [Group G] [MulAction G X] : MulAction G (I × X) where
  smul g p := (p.1,g • p.2)
  one_smul _ := Prod.ext rfl (one_smul G _)
  mul_smul g h _ := Prod.ext rfl (mul_smul g h _)

attribute [local instance] cylAct
local instance : ContinuousConstSMul G (I × X) :=
  ⟨fun g => continuous_fst.prodMk (continuous_snd.const_smul g)⟩

section
variable [CWStructure X] (O : CellOrbits G X)
local instance : CWStructure (I × X) := cylinderCWStructure X

private inductive Slot : ℕ → Type u
  | face (n : ℕ) (b : Bool) (i : O.Index n) : Slot n
  | side (n : ℕ) (i : O.Index n) : Slot (n+1)

private def stab : ∀ {n}, Slot O n → Subgroup G
  | _, .face n _ i => O.stabilizer n i
  | _, .side n i => O.stabilizer n i

private def encode : ∀ n, (Σ i : Slot O n, Coset (stab O i)) → CylinderCell X n
  | _, ⟨.face n b i,q⟩ => .horizontal n b (O.label n ⟨i,q⟩)
  | _, ⟨.side n i,q⟩ => .prism n (O.label n ⟨i,q⟩)

private def decode : ∀ n, CylinderCell X n → (Σ i : Slot O n, Coset (stab O i))
  | _, .horizontal n b c => ⟨.face n b ((O.label n).symm c).1, ((O.label n).symm c).2⟩
  | _, .prism n c => ⟨.side n ((O.label n).symm c).1, ((O.label n).symm c).2⟩

private def cylinderOrbits : CellOrbits G (I × X) where
  Index := Slot O
  stabilizer _ := stab O
  label n := {
    toFun := encode O n
    invFun := decode O n
    left_inv := by
      rintro ⟨i,q⟩
      cases i with
      | face n b i => exact congrArg (fun z : Σ i, Coset (O.stabilizer n i) =>
          (⟨Slot.face n b z.1,z.2⟩ : Σ i, Coset (stab O i))) ((O.label n).symm_apply_apply ⟨i,q⟩)
      | side n i => exact congrArg (fun z : Σ i, Coset (O.stabilizer n i) =>
          (⟨Slot.side n z.1,z.2⟩ : Σ i, Coset (stab O i))) ((O.label n).symm_apply_apply ⟨i,q⟩)
    right_inv := by
      intro c
      change CylinderCell X n at c
      cases c <;> simp [encode,decode] }
  action := by
    intro n i q g d
    cases i with
    | face n b i => exact Prod.ext rfl (O.action n i q g d)
    | side n i => exact Prod.ext rfl (O.action n i q g (prismHomeomorph n d).2)
end

open private cwTopologyEq from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_21
private abbrev ends (W : Type u) := {p : I × W | p.1 = 0 ∨ p.1 = 1}

omit [CompactlyGeneratedSpace X] in
private lemma cylinderPair [CWStructure X] (O : CellOrbits G X) :
    ∃ R : RelativeCWAttachment (I × X) (ends X),
      Nonempty (RelativeOrbits R G) := by
  let _ := cylinderCWStructure X
  have : CompactlyGeneratedSpace (I × X) := ⟨(cwTopologyEq _).symm.le⟩
  have hc : IsClosed (ends X) :=
    (isClosed_eq continuous_fst continuous_const).union (isClosed_eq continuous_fst continuous_const)
  obtain ⟨A,hA⟩ := exists_subcomplex_of_closed_cellUnion _ hc (by
    intro z hz
    obtain ⟨⟨n,c⟩,h⟩ := HCells.selectCell z.2
    obtain ⟨b,hb⟩ : ∃ b, z.1 = endpoint b := by
      rcases hz with h|h
      · exact ⟨false,h⟩
      · exact ⟨true,h⟩
    refine ⟨n,CylinderCell.horizontal n b c,?_⟩
    rw [openCell_horizontal]
    refine ⟨⟨hb,h⟩,fun p hp => ?_⟩
    change p.1 = 0 ∨ p.1 = 1
    rw [show p.1 = z.1 from Eq.trans hp.1 hb.symm]
    exact hz)
  rw [← hA]
  apply relativeOfSubcomplex (cylinderOrbits O) A
  rw [hA]
  exact fun _ _ h => h

variable {W : Type u} [TopologicalSpace W] [CompactlyGeneratedSpace W]
  [MulAction G W] [ContinuousConstSMul G W]
  (f : rawMap G X Y) (hx : hasCellOrbits G X) (hy : hasCellOrbits G Y) (hf : weakOnFixed f)
include hx hy hf

private lemma surj (hw : hasCellOrbits G W) (b : rawMap G W Y) :
    ∃ (r : rawMap G W X) (K : C(I × W,Y)),
      (∀ (g : G) t w, K (t,g • w) = g • K (t,w)) ∧
      (∀ w, K (0,w) = f.val (r.val w)) ∧ ∀ w, K (1,w) = b.val w := by
  obtain ⟨cw,⟨O⟩⟩ := hw
  let _ := action f
  obtain ⟨R,⟨D⟩⟩ := relativeOfSubcomplex O (emptySubcomplex W) (by simp)
  have he (x : (emptySubcomplex W).carrier) : False := by simpa using x.property
  let a : C((emptySubcomplex W).carrier,mappingPath f.val) :=
    ⟨fun x => (he x).elim, continuous_iff_continuousAt.mpr fun x => (he x).elim⟩
  obtain ⟨l,_,hl⟩ := (lifting f hx hy hf).2.2.2 R D b a (fun _ x => (he x).elim) (fun x => (he x).elim)
  let r : rawMap G W X := ⟨⟨_,(continuous_pathSource f.val).comp l.val.continuous⟩,
    fun g x => congrArg (pathSource f.val) (l.property g x)⟩
  have hc : Continuous (fun w => run (l.val w)) :=
    continuous_forgetK.comp (continuous_subtype_val.comp
      (continuous_forgetK.comp l.val.continuous)).snd
  exact ⟨r,⟨fun p => run (l.val p.2) p.1,(hc.comp continuous_snd).eval continuous_fst⟩,
    fun g t w => congrArg (fun z => run z t) (l.property g w),
    fun w => (forgetK (l.val w)).property,hl⟩

omit [CompactlyGeneratedSpace W] in
private lemma inj (hw : hasCellOrbits G W) (u v : rawMap G W X)
    (B : rawMap G (I × W) Y)
    (h₀ : ∀ w, B.val (0,w) = f.val (u.val w))
    (h₁ : ∀ w, B.val (1,w) = f.val (v.val w)) :
    ∃ H : C(I × W,X), (∀ (g : G) t w, H (t,g • w) = g • H (t,w)) ∧
      (∀ w, H (0,w) = u.val w) ∧ ∀ w, H (1,w) = v.val w := by
  classical
  obtain ⟨cw,⟨O⟩⟩ := hw
  obtain ⟨R,⟨D⟩⟩ := cylinderPair O
  let _ := action f
  have hc : IsClopen {p : ends W | p.val.1 = 0} := by
    have ht : Continuous (fun p : ends W => p.val.1) := continuous_subtype_val.fst
    refine ⟨isClosed_eq ht continuous_const,isClosed_compl_iff.mp ?_⟩
    have e : {p : ends W | p.val.1 = 0}ᶜ = {p : ends W | p.val.1 = 1} := by
      ext p
      change p.val.1 ≠ 0 ↔ p.val.1 = 1
      exact ⟨fun h => p.property.resolve_left h, fun h => by rw [h]; exact one_ne_zero⟩
    rw [e]
    exact isClosed_eq ht continuous_const
  let a : C(ends W,X) :=
    ⟨fun p => if p.val.1 = 0 then u.val p.val.2 else v.val p.val.2,
      Continuous.if (by rw [hc.frontier_eq]; simp)
        (u.val.continuous.comp continuous_subtype_val.snd)
        (v.val.continuous.comp continuous_subtype_val.snd)⟩
  let c : C(ends W,mappingPath f.val) :=
    ⟨fun p => constantPath f.val (a p),(continuous_constantPath f.val).comp a.continuous⟩
  have ec (g : G) (x y : ends W) (e : y.val = g • x.val) :
      c y = act f g (c x) := by
    have ea : a y = g • a x := by
      change (if y.val.1 = 0 then u.val y.val.2 else v.val y.val.2) = g •
        (if x.val.1 = 0 then u.val x.val.2 else v.val x.val.2)
      rw [show y.val.1 = x.val.1 from by rw [e]; rfl,
        show y.val.2 = g • x.val.2 from by rw [e]; rfl]
      split <;> first | apply u.property | apply v.property
    exact extPath ea (fun _ => (congrArg f.val ea).trans (f.property g _))
  have pc (x : ends W) : pathProj f.val (c x) = B.val x.val := by
    obtain ⟨⟨t,w⟩,h⟩ := x
    change f.val (if t = 0 then u.val w else v.val w) = B.val (t,w)
    change t = 0 ∨ t = 1 at h
    rcases h with rfl|rfl
    · simpa using (h₀ w).symm
    · simpa using (h₁ w).symm
  obtain ⟨l,hl,_⟩ := (lifting f hx hy hf).2.2.2 R D B c ec pc
  refine ⟨⟨_,(continuous_pathSource f.val).comp l.val.continuous⟩,
    fun g t w => congrArg (pathSource f.val) (l.property g (t,w)),?_,?_⟩
  · intro w
    exact (congrArg (pathSource f.val) (hl ⟨(0,w),Or.inl rfl⟩)).trans (ite_eq_left rfl)
  · intro w
    exact (congrArg (pathSource f.val) (hl ⟨(1,w),Or.inr rfl⟩)).trans (ite_eq_right one_ne_zero)

omit hx hy hf
theorem whitehead : Spec.whitehead.{u} := by
  intro G X Y _ _ _ _ _ _ _ _ _ _ f hx hy hf
  obtain ⟨r,K,ek,k₀,k₁⟩ := surj f hx hy hf hy ⟨ContinuousMap.id Y,fun _ _ => rfl⟩
  let u : rawMap G X X := ⟨r.val.comp f.val,fun g x => by
    simp only [ContinuousMap.comp_apply,f.property,r.property]⟩
  let B : rawMap G (I × X) Y :=
    ⟨⟨fun p => K (p.1,f.val p.2),K.continuous.comp
      (continuous_fst.prodMk (f.val.continuous.comp continuous_snd))⟩,fun g p => by
        change K (p.1,f.val (g • p.2)) = g • K (p.1,f.val p.2)
        rw [f.property,ek]⟩
  obtain ⟨H,eh,h₀,h₁⟩ := inj f hx hy hf hx u ⟨ContinuousMap.id X,fun _ _ => rfl⟩ B
    (fun x => k₀ (f.val x)) (fun x => k₁ (f.val x))
  exact ⟨r,H,K,eh,ek,h₀,h₁,k₀,k₁⟩
end JointTopology.Homotopy.Equivariant
