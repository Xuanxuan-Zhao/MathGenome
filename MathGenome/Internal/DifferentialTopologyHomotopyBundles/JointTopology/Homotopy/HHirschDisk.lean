import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Products
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HHirschDisk
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.PrismHomotopy
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCGMaps
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HUniversalPrimitive
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HTwist

noncomputable section
universe u
namespace JointTopology.Homotopy.HHirschDisk
open Spec HUniversalPrimitive HUniversalPrimitive.Spec HPrism.Spec PL Twist
open scoped TensorProduct unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {S : SimplexSystem} (P : PolynomialForms.{u} S)
  {E D : Type u} [TopologicalSpace E] [TopologicalSpace D]
  {ι : Type} {m n : ℕ}

lemma diskPrimitive (e : D ≃ₜ Cube n) (a : Form P D (m+1))
    (ha : (Alg P D).d a.val = 0) :
    ∃ b : Form P D m, (Alg P D).d b.val = a.val := by
  let H : ContinuousMap.Homotopy (ContinuousMap.id D)
      (ContinuousMap.const D (e.symm 0)) := {
    toFun := fun z => e.symm (fun i => unitInterval.symm z.1 * e z.2 i)
    continuous_toFun := by fun_prop
    map_zero_left := by intro z; simp
    map_one_left := by intro z; simp; rfl }
  obtain ⟨J,hJ⟩ := (DeRham.comparisonTheorem P).1
  obtain ⟨b,hb⟩ := null_primitive P J hJ _ _ H a ha
  exact ⟨b,hb.trans ((C5_11.spaceLaws P).1 _ _)⟩

variable {A B C : CDGA.{u}} {ω : ι → ↥(A.grade (m+1))}

def compose (g : CDGA.Hom B C) (f : CDGA.Hom A B) : CDGA.Hom A C where
  toAlgHom := g.toAlgHom.comp f.toAlgHom
  graded h := g.graded (f.graded h)
  chain a := by simp only [AlgHom.comp_apply,f.chain,g.chain]

lemma letters_ext {f g : Lambda (V ι m) →ₐ[ℚ] A}
    (h : ∀ i, f (letterAt m i) = g (letterAt m i)) : f = g := by
  apply HFreeAlgebra.gen_ext
  intro j x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add _ _ l r => simp only [map_add,l,r]
  | single i q =>
    obtain ⟨i,rfl⟩ := i
    rw [show Finsupp.single (⟨i,rfl⟩ : {_i : ι // j = j}) q =
        q • Finsupp.single ⟨i,rfl⟩ (1 : ℚ) by simp, map_smul,map_smul,map_smul]
    exact congrArg (fun z : A => q • z) (h i)

lemma ext_alg (U : Extension A m ω) {f g : U.T →ₐ[ℚ] B}
    (hl : ∀ a, f (U.l.toAlgHom a) = g (U.l.toAlgHom a))
    (hj : ∀ i, f (U.j (letterAt m i)) = g (U.j (letterAt m i))) : f = g := by
  have eq : f.comp U.j = g.comp U.j := letters_ext (A := B) hj
  apply AlgHom.ext
  intro x
  obtain ⟨y,rfl⟩ := U.e.surjective x
  induction y using TensorProduct.inductionOn with
  | add _ _ h k => simp only [map_add,h,k]
  | tmul a v =>
    rw [U.pure,map_mul,map_mul,hl,show f (U.j v) = g (U.j v) from DFunLike.congr_fun eq v]

lemma letter_mem (U : Extension A m ω) (i : ι) : U.j (letterAt m i) ∈ U.T.grade m := by
  apply U.graded
  apply Submodule.subset_span
  have h := Monomial.cons (V := V ι m) m (Finsupp.single ⟨i,rfl⟩ 1) Monomial.unit
  rw [mul_one] at h
  exact h

lemma factors (U : Extension A m ω) {τ : ι → ↥(B.grade (m+1))} (L : Extension B m τ)
    (R : CDGA.Hom U.T L.T) (t : CDGA.Hom A B)
    (hl : ∀ a, R.toAlgHom (U.l.toAlgHom a) = L.l.toAlgHom (t.toAlgHom a))
    (hj : ∀ i, R.toAlgHom (U.j (letterAt m i)) = L.j (letterAt m i))
    (G : CDGA.Hom U.T C) (b : CDGA.Hom B C)
    (hb : ∀ a, G.toAlgHom (U.l.toAlgHom a) = b.toAlgHom (t.toAlgHom a)) :
    ∀ z, R.toAlgHom z = 0 → G.toAlgHom z = 0 := by
  obtain ⟨g,hg,_⟩ := eval_algebra L b (G.toAlgHom.comp U.j)
    (fun j v hv => G.graded (U.graded j v hv))
  have eq : g.comp R.toAlgHom = G.toAlgHom := by
    apply ext_alg U
    · intro a
      rw [AlgHom.comp_apply,hl,hb]
      simpa using hg (t.toAlgHom a) 1
    · intro i
      rw [AlgHom.comp_apply,hj]
      simpa using hg 1 (letterAt m i)
  intro z hz
  rw [← eq,AlgHom.comp_apply,hz,map_zero]

lemma relative_map (p : C(E,D)) (Z : Set D) {α : ι → Form P D (m+1)}
    (U : Extension (Alg P D) m α)
    (L : Extension (Alg P ↥Z) m (fun i => res P (incl Z) _ (α i)))
    (R : CDGA.Hom U.T L.T) (F : CDGA.Hom U.T (Alg P E))
    (hl : ∀ a, R.toAlgHom (U.l.toAlgHom a) = L.l.toAlgHom ((pull P (incl Z)).toAlgHom a))
    (hj : ∀ v, R.toAlgHom (U.j v) = L.j v)
    (hf : ∀ a, F.toAlgHom (U.l.toAlgHom a) = (pull P p).toAlgHom a) :
    ∀ z ∈ LinearMap.ker R.toAlgHom.toLinearMap, F.toAlgHom z ∈ relative P (p ⁻¹' Z) := by
  let q : C(↥(p ⁻¹' Z),↥Z) :=
    ⟨fun z => ⟨p z.val,z.property⟩, (p.continuous.comp continuous_subtype_val).subtype_mk _⟩
  apply factors U L R (pull P (incl Z)) hl (fun i => hj _)
    (compose (pull P (incl (p ⁻¹' Z))) F) (pull P q)
  intro a
  change (pull P _).toAlgHom (F.toAlgHom _) = _
  rw [hf,pull_comp,pull_comp]
  rfl

abbrev Flat (A : CDGA.{u}) (ι : Type) (m : ℕ) :=
  Extension A m (fun _ : ι => 0)

lemma untwist (U : Extension A m ω) (T : Flat A ι m)
    (γ : ι → ↥(A.grade m)) (hγ : ∀ i, A.d (γ i).val = (ω i).val) :
    ∃ f : CDGA.Hom T.T U.T, Function.Bijective f.toAlgHom ∧
      (∀ a, f.toAlgHom (T.l.toAlgHom a) = U.l.toAlgHom a) ∧
      ∀ i, f.toAlgHom (T.j (letterAt m i)) =
        U.j (letterAt m i) - U.l.toAlgHom (γ i).val := by
  obtain ⟨f,fl,fj⟩ := extension_map T U.l
    (fun i => ⟨_,sub_mem (letter_mem U i) (U.l.graded (γ i).property)⟩)
    (fun i => by
      dsimp only [Submodule.coe_zero]
      rw [map_sub,U.twist,← U.l.chain,hγ,sub_self,map_zero])
  obtain ⟨g,gl,gj⟩ := extension_map U T.l
    (fun i => ⟨_,add_mem (letter_mem T i) (T.l.graded (γ i).property)⟩)
    (fun i => by
      dsimp only
      rw [map_add,T.twist,← T.l.chain,hγ,Submodule.coe_zero,map_zero,zero_add])
  dsimp only at fj gj
  have gf : g.toAlgHom.comp f.toAlgHom = AlgHom.id ℚ T.T := by
    apply ext_alg T
    · intro a; simp only [AlgHom.comp_apply,fl,gl,AlgHom.id_apply]
    · intro i; simp only [AlgHom.comp_apply,fj,map_sub,gj,gl,add_sub_cancel_right,AlgHom.id_apply]
  have fg : f.toAlgHom.comp g.toAlgHom = AlgHom.id ℚ U.T := by
    apply ext_alg U
    · intro a; simp only [AlgHom.comp_apply,gl,fl,AlgHom.id_apply]
    · intro i; simp only [AlgHom.comp_apply,gj,map_add,fj,fl,sub_add_cancel,AlgHom.id_apply]
  exact ⟨f,⟨Function.LeftInverse.injective (g := g.toAlgHom)
    (fun x => DFunLike.congr_fun gf x), fun y => ⟨g.toAlgHom y,DFunLike.congr_fun fg y⟩⟩,fl,fj⟩

lemma flatRestriction (T : Flat A ι m) (N : Flat B ι m) (t : CDGA.Hom A B) :
    ∃ q : CDGA.Hom T.T N.T,
      (∀ a, q.toAlgHom (T.l.toAlgHom a) = N.l.toAlgHom (t.toAlgHom a)) ∧
      ∀ v, q.toAlgHom (T.j v) = N.j v := by
  obtain ⟨q,ql,qj⟩ := extension_map T (compose N.l t)
    (fun i => ⟨_,letter_mem N i⟩) (fun i => by simp [N.twist])
  have he : q.toAlgHom.comp T.j = N.j := letters_ext (A := N.T) qj
  exact ⟨q,ql,fun v => DFunLike.congr_fun he v⟩

lemma changeSource (f : CDGA.Hom A B) (F : CDGA.Hom B C)
    (hf : Function.Bijective f.toAlgHom)
    (K : Submodule ℚ A) (L : Submodule ℚ B) (W : Submodule ℚ C)
    (mem : ∀ a, a ∈ K ↔ f.toAlgHom a ∈ L)
    (h : IsoH A.d C.d (compose F f).toAlgHom.toLinearMap K ⊥ W ⊥) :
    IsoH B.d C.d F.toAlgHom.toLinearMap L ⊥ W ⊥ := by
  simp only [IsoH, Submodule.mem_bot] at h ⊢
  constructor
  · intro b hb db y hy eq
    obtain ⟨a,rfl⟩ := hf.2 b
    have da : A.d a = 0 := hf.1 (by rw [f.chain,map_zero]; exact db)
    obtain ⟨z,hz,ez⟩ := h.1 a ((mem a).mpr hb) (da) y hy eq
    refine ⟨_,(mem z).mp hz,?_⟩
    rw [← f.chain,← map_sub,ez,map_zero]
  · intro y hy dy
    obtain ⟨a,ha,da,b,hb,eq⟩ := h.2 y hy dy
    exact ⟨_,(mem a).mp ha,(by
      rw [← f.chain,da,map_zero]),b,hb,eq⟩

open HCG.Spec

/-- Remaining product calculation with zero twist. -/
def FlatComparison : Prop :=
  ∀ {S : SimplexSystem} (P : PolynomialForms.{u} S)
    {D E : Type u} [TopologicalSpace D] [TopologicalSpace E] [Generated D] [Generated E]
    (n : ℕ) (e : D ≃ₜ Cube n) (p : C(E,D)), C1_5.Spec.IsHurewiczFibration.{u,u,u} p →
    ∀ (x : D) (ι : Type) [Fintype ι] (r : ℕ),
    let A := e ⁻¹' HTransport.Spec.bd n
    let t := pull P (incl A)
    ∀ (U : Flat (Alg P D) ι (r+1)) (L : Flat (Alg P ↥A) ι (r+1))
      (R : CDGA.Hom U.T L.T) (F : CDGA.Hom U.T (Alg P E)),
    (∀ a, R.toAlgHom (U.l.toAlgHom a) = L.l.toAlgHom (t.toAlgHom a)) →
    (∀ v, R.toAlgHom (U.j v) = L.j v) →
    (∀ a, F.toAlgHom (U.l.toAlgHom a) = (pull P p).toAlgHom a) →
    FreeOnFiber P p x (F.toAlgHom.comp U.j) →
    IsoH U.T.d (Alg P E).d F.toAlgHom.toLinearMap
      (LinearMap.ker R.toAlgHom.toLinearMap) ⊥ (relative P (p ⁻¹' A)) ⊥

theorem reduceToFlat (h : FlatComparison.{u}) : Spec.diskComparison.{u} := by
  intro S P D E _ _ _ _ n e p hp x ι _ r ω hω A t U L R F rl rj fl free
  refine ⟨relative_map P p A U L R F rl rj fl,?_⟩
  choose γ hγ using fun i => diskPrimitive P e (ω i) (hω i)
  obtain ⟨T⟩ : Nonempty (Flat (Alg P D) ι (r+1)) :=
    extension_exists _ (fun i => map_zero _)
  obtain ⟨N⟩ : Nonempty (Flat (Alg P ↥A) ι (r+1)) :=
    extension_exists _ (fun i => map_zero _)
  obtain ⟨f,bf,lf,jf⟩ := untwist U T γ hγ
  obtain ⟨g,bg,lg,jg⟩ := untwist L N (fun i => res P (incl A) _ (γ i))
    (fun i => (t.chain _).symm.trans (congrArg t.toAlgHom (hγ i)))
  obtain ⟨q,ql,qj⟩ := flatRestriction T N t
  have sq : g.toAlgHom.comp q.toAlgHom = R.toAlgHom.comp f.toAlgHom := by
    apply ext_alg T
    · intro a; rw [AlgHom.comp_apply,ql,lg,AlgHom.comp_apply,lf,rl]
    · intro i
      rw [AlgHom.comp_apply,qj,jg,AlgHom.comp_apply,jf,map_sub,rj,rl]
      rfl
  apply changeSource f F bf (LinearMap.ker q.toAlgHom.toLinearMap)
  · intro a
    change q.toAlgHom a = 0 ↔ R.toAlgHom (f.toAlgHom a) = 0
    rw [← show g.toAlgHom (q.toAlgHom a) = R.toAlgHom (f.toAlgHom a) from
      DFunLike.congr_fun sq a, map_eq_zero_iff _ bg.1]
  apply h P n e p hp x ι r T N q _ ql qj
  · intro a; exact (congrArg F.toAlgHom (lf a)).trans (fl a)
  · let i := incl {z | p z = x}
    have eq : (pull P i).toAlgHom.comp ((compose F f).toAlgHom.comp T.j) =
        (pull P i).toAlgHom.comp (F.toAlgHom.comp U.j) := by
      apply letters_ext (A := Alg P ↥{z | p z = x})
      intro k
      simp only [compose,AlgHom.comp_apply,jf,map_sub,fl]
      rw [pull_comp P i p, show p.comp i = ContinuousMap.const _ x from
        ContinuousMap.ext (fun z => z.property),constant_zero P x (γ k),sub_zero]
    unfold FreeOnFiber at *
    dsimp only
    rw [eq]
    exact free

lemma restriction_surjective (Z : Set D) :
    Function.Surjective (pull P (incl Z)).toAlgHom := by
  have : CategoryTheory.Mono (TopCat.ofHom (incl Z)) :=
    (TopCat.mono_iff_injective _).mpr Subtype.val_injective
  obtain ⟨J,hJ⟩ := (DeRham.comparisonTheorem P).1
  obtain ⟨_,_,_,_,_,_,_,h,_⟩ := (DeRham.comparisonTheorem P).2 J hJ
  exact (h (TopCat.toSSet.map (TopCat.ofHom (incl Z)))).1

lemma extension_surjective (U : Extension A m ω) {τ : ι → ↥(B.grade (m+1))}
    (L : Extension B m τ) (R : CDGA.Hom U.T L.T) (t : CDGA.Hom A B)
    (hl : ∀ a, R.toAlgHom (U.l.toAlgHom a) = L.l.toAlgHom (t.toAlgHom a))
    (hj : ∀ v, R.toAlgHom (U.j v) = L.j v)
    (ht : Function.Surjective t.toAlgHom) : Function.Surjective R.toAlgHom := by
  intro z
  obtain ⟨y,rfl⟩ := L.e.surjective z
  induction y using TensorProduct.inductionOn with
  | tmul a v =>
    obtain ⟨b,rfl⟩ := ht a
    exact ⟨U.l.toAlgHom b * U.j v, by rw [map_mul,hl,hj,L.pure]⟩
  | add _ _ h k =>
    obtain ⟨a,ha⟩ := h
    obtain ⟨b,hb⟩ := k
    exact ⟨a+b,by rw [map_add,ha,hb,map_add]⟩

lemma kernelComparison {G : CDGA.{u}} (R : CDGA.Hom A B) (s : CDGA.Hom C G)
    (F : CDGA.Hom A C) (H : CDGA.Hom B G)
    (r : Function.Surjective R.toAlgHom) (t : Function.Surjective s.toAlgHom)
    (comm : ∀ a, H.toAlgHom (R.toAlgHom a) = s.toAlgHom (F.toAlgHom a))
    (hf : F.IsQuasiIso) (hh : H.IsQuasiIso) :
    IsoH A.d C.d F.toAlgHom.toLinearMap (LinearMap.ker R.toAlgHom.toLinearMap) ⊥
      (LinearMap.ker s.toAlgHom.toLinearMap) ⊥ := by
  apply pairIso
  intro x hx y hy dx dy
  change R.toAlgHom x = 0 at hx
  change s.toAlgHom y = 0 at hy
  obtain ⟨a,_,ha,b,_,hb⟩ := exact_of_quasi F hf x trivial y trivial dx dy
  change y = F.toAlgHom a + C.d b at hb
  rw [ha,R.chain] at hx
  rw [hb,map_add,← comm,s.chain] at hy
  obtain ⟨c,_,hc,d,_,hd⟩ := exact_of_quasi H hh (R.toAlgHom a) trivial
    (-s.toAlgHom b) trivial hx (by rw [map_neg]; exact eq_neg_of_add_eq_zero_left hy)
  change -s.toAlgHom b = H.toAlgHom c + G.d d at hd
  obtain ⟨l,rfl⟩ := r c
  obtain ⟨k,rfl⟩ := t d
  refine ⟨a - A.d l,?_,?_,b + F.toAlgHom l + C.d k,?_,?_⟩
  · change R.toAlgHom _ = 0
    rw [map_sub,R.chain,hc,sub_self]
  · rw [map_sub,A.square,sub_zero,ha]
  · change s.toAlgHom _ = 0
    rw [map_add,map_add,← comm,s.chain,add_assoc,← hd,add_neg_cancel]
  · change y = F.toAlgHom _ + _
    rw [hb,map_sub,F.chain,map_add,map_add,C.square]
    abel

def restrictBase (p : C(E,D)) (Z : Set D) : C(↥(p ⁻¹' Z),↥Z) :=
  ⟨fun z => ⟨p z.val,z.property⟩, (p.continuous.comp continuous_subtype_val).subtype_mk _⟩

lemma boundaryMap (p : C(E,D)) (Z : Set D)
    (U : Flat (Alg P D) ι m) (L : Flat (Alg P ↥Z) ι m)
    (R : CDGA.Hom U.T L.T) (F : CDGA.Hom U.T (Alg P E))
    (hl : ∀ a, R.toAlgHom (U.l.toAlgHom a) = L.l.toAlgHom ((pull P (incl Z)).toAlgHom a))
    (hj : ∀ v, R.toAlgHom (U.j v) = L.j v)
    (hf : ∀ a, F.toAlgHom (U.l.toAlgHom a) = (pull P p).toAlgHom a) :
    ∃ H : CDGA.Hom L.T (Alg P ↥(p ⁻¹' Z)),
      (∀ a, H.toAlgHom (L.l.toAlgHom a) = (pull P (restrictBase p Z)).toAlgHom a) ∧
      ∀ z, H.toAlgHom (R.toAlgHom z) = (pull P (incl (p ⁻¹' Z))).toAlgHom (F.toAlgHom z) := by
  let G := compose (pull P (incl (p ⁻¹' Z))) F
  obtain ⟨H,bl,bj⟩ := extension_map L (pull P (restrictBase p Z))
    (fun i => ⟨_,G.graded (letter_mem U i)⟩)
    (fun i => by
      change (Alg P _).d (G.toAlgHom _) = _
      simp only [← G.chain,U.twist,Submodule.coe_zero,map_zero])
  refine ⟨H,bl,?_⟩
  have sq : H.toAlgHom.comp R.toAlgHom = G.toAlgHom := by
    apply ext_alg U
    · intro a
      simp only [G,compose,AlgHom.comp_apply,hl,bl,hf,pull_comp]
      rfl
    · intro i
      rw [AlgHom.comp_apply,hj]
      exact bj i
  exact fun z => DFunLike.congr_fun sq z

/-- Absolute product comparisons needed for the disk and the sphere. -/
def AbsoluteComparison : Prop :=
  ∀ {S : SimplexSystem} (P : PolynomialForms.{u} S)
    {D E : Type u} [TopologicalSpace D] [TopologicalSpace E] [Generated D] [Generated E]
    (n : ℕ) (e : D ≃ₜ Cube n) (p : C(E,D)), C1_5.Spec.IsHurewiczFibration.{u,u,u} p →
    ∀ (x : D) (ι : Type) [Fintype ι] (r : ℕ),
    let Z := e ⁻¹' HTransport.Spec.bd n
    ∀ (U : Flat (Alg P D) ι (r+1)) (L : Flat (Alg P ↥Z) ι (r+1))
      (F : CDGA.Hom U.T (Alg P E)) (H : CDGA.Hom L.T (Alg P ↥(p ⁻¹' Z))),
    (∀ a, F.toAlgHom (U.l.toAlgHom a) = (pull P p).toAlgHom a) →
    (∀ a, H.toAlgHom (L.l.toAlgHom a) = (pull P (restrictBase p Z)).toAlgHom a) →
    (∀ v, H.toAlgHom (L.j v) = (pull P (incl (p ⁻¹' Z))).toAlgHom (F.toAlgHom (U.j v))) →
    FreeOnFiber P p x (F.toAlgHom.comp U.j) →
    F.IsQuasiIso ∧ H.IsQuasiIso

theorem reduceToAbsolute (h : AbsoluteComparison.{u}) : Spec.diskComparison.{u} := by
  apply reduceToFlat
  intro S P D E _ _ _ _ n e p hp x ι _ r Z t U L R F hl hj hf free
  obtain ⟨H,bl,sq⟩ := boundaryMap P p Z U L R F hl hj hf
  obtain ⟨qF,qH⟩ := h P n e p hp x ι r U L F H hf bl
    (fun v => by rw [← hj,sq]) free
  exact kernelComparison R (pull P (incl (p ⁻¹' Z))) F H
    (extension_surjective U L R t hl hj (restriction_surjective P Z))
    (restriction_surjective P _) sq qF qH


open HCGMaps

/-- Moving a point of E to a specified fiber along the straight segment.
On a constant segment the lift stays in the same fiber, although it need
not be constant. -/
lemma moveToFiber [Generated E] [Generated D] (e : D ≃ₜ Cube n)
    (p : C(E,D)) (hp : C1_5.Spec.IsHurewiczFibration.{u,u,u} p) :
    ∃ L : C((E × D) × I,E), (∀ z, L (z,0) = z.1) ∧
      (∀ z, p (L (z,1)) = z.2) ∧ ∀ a t, p (L ((a,p a),t)) = p a := by
  let : CompactSpace D := e.symm.compactSpace
  let : T2Space D := e.symm.t2Space
  let := generatedProduct E D
  let b : C((E × D) × I,D) :=
    ⟨fun z => e.symm (fun i =>
      Set.Icc.convexComb (e (p z.1.1) i) (e z.1.2 i) z.2),
      e.symm.continuous.comp (continuous_pi fun i =>
        Set.Icc.continuous_convexComb_prod.comp
          (f := fun z : (E × D) × I => (e (p z.1.1) i,e z.1.2 i,z.2)) (by fun_prop))⟩
  obtain ⟨g,hg,hs⟩ := hp (E × D) ⟨_,b.continuous.comp forgetContinuous⟩
    ⟨Prod.fst,continuous_fst⟩ (fun z => by change p z.1 = b (z,0); simp [b])
  let L : C((E × D) × I,E) := ⟨_,g.continuous.comp (product (E × D) I)⟩
  change ∀ z t, p (L (z,t)) = b (z,t) at hs
  exact ⟨L,hg,fun z => (hs z 1).trans (by simp [b]),
    fun a t => (hs (a,p a) t).trans (by simp [b,Set.Icc.convexComb_eq])⟩

def graph (p : C(E,D)) (Z : Set D) : C(↥(p ⁻¹' Z), E × ↥Z) :=
  ⟨fun z => (z.val,restrictBase p Z z),continuous_subtype_val.prodMk (restrictBase p Z).continuous⟩

lemma graphEquivalence [Generated E] [Generated D] (e : D ≃ₜ Cube n)
    (p : C(E,D)) (hp : C1_5.Spec.IsHurewiczFibration.{u,u,u} p) (Z : Set D) :
    ∃ g : C(E × ↥Z,↥(p ⁻¹' Z)),
      ContinuousMap.Homotopic (ContinuousMap.id _) (g.comp (graph p Z)) ∧
      ContinuousMap.Homotopic (ContinuousMap.id _) ((graph p Z).comp g) := by
  obtain ⟨L,h0,h1,hs⟩ := moveToFiber e p hp
  let g : C(E × ↥Z,↥(p ⁻¹' Z)) :=
    ⟨fun z => ⟨L ((z.1,z.2.val),1),show p (L _) ∈ Z by rw [h1]; exact z.2.property⟩,
      by fun_prop⟩
  refine ⟨g,⟨?_⟩,⟨?_⟩⟩
  · exact {
      toFun := fun z => ⟨L ((z.2.val,p z.2.val),z.1),
        show p (L _) ∈ Z by rw [hs]; exact z.2.property⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun z => Subtype.ext (h0 _)
      map_one_left := fun _ => rfl }
  · exact {
      toFun := fun z => (L ((z.2.1,z.2.2.val),z.1),z.2.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun z => Prod.ext (h0 _) rfl
      map_one_left := fun z => Prod.ext rfl (Subtype.ext (h1 (z.1,z.2.val)).symm) }


lemma fiberEquivalence [Generated E] [Generated D] (e : D ≃ₜ Cube n)
    (p : C(E,D)) (hp : C1_5.Spec.IsHurewiczFibration.{u,u,u} p) (x : D) :
    let i := incl {z | p z = x}
    ∃ g : C(E,↥{z | p z = x}),
      ContinuousMap.Homotopic (ContinuousMap.id _) (g.comp i) ∧
      ContinuousMap.Homotopic (ContinuousMap.id _) (i.comp g) := by
  intro i
  obtain ⟨L,h0,h1,hs⟩ := moveToFiber e p hp
  let g : C(E,↥{z | p z = x}) :=
    ⟨fun z => ⟨L ((z,x),1),h1 (z,x)⟩,by fun_prop⟩
  refine ⟨g,⟨?_⟩,⟨?_⟩⟩
  · exact {
      toFun := fun z => ⟨L ((z.2.val,x),z.1),
        show p (L _) = x from (congrArg (fun d => p (L ((z.2.val,d),z.1))) (show p z.2.val = x from z.2.property).symm).trans ((hs _ _).trans z.2.property)⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun z => Subtype.ext (h0 _)
      map_one_left := fun _ => rfl }
  · exact {
      toFun := fun z => L ((z.2,x),z.1)
      continuous_toFun := by fun_prop
      map_zero_left := fun z => h0 _
      map_one_left := fun _ => rfl }

lemma graded_d (A : CDGA.{u}) (n : ℕ) (a : A) :
    A.d (GradedAlgebra.proj A.grade n a) = GradedAlgebra.proj A.grade (n+1) (A.d a) := by
  induction a using DirectSum.Decomposition.inductionOn A.grade with
  | zero => simp
  | add _ _ h k => simp only [map_add,h,k]
  | @homogeneous i x =>
    by_cases hi : i = n
    · subst i
      simp only [GradedAlgebra.proj_apply,DirectSum.decompose_of_mem_same _ x.property,
        DirectSum.decompose_of_mem_same _ (A.degree x.property)]
    · simp only [GradedAlgebra.proj_apply,DirectSum.decompose_of_mem_ne _ x.property hi,
        DirectSum.decompose_of_mem_ne _ (A.degree x.property) (Nat.succ_ne_succ_iff.mpr hi),map_zero]

lemma cycle_induction (A : CDGA.{u}) (Q : A → Prop) (zero : Q 0)
    (add : ∀ x y, Q x → Q y → Q (x+y))
    (hom : ∀ i (x : ↥(A.grade i)), A.d x.val = 0 → Q x.val)
    (a : A) (ha : A.d a = 0) : Q a := by
  classical
  have allQ (s : Finset ℕ) : Q (∑ i ∈ s, (DirectSum.decompose A.grade a i : A)) := by
    induction s using Finset.induction_on with
    | empty => simpa using zero
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      apply add _ _ _ ih
      apply hom
      change A.d (GradedAlgebra.proj A.grade i a) = 0
      rw [graded_d,ha,map_zero]
  exact (DirectSum.sum_support_decompose A.grade a) ▸ allQ (DirectSum.decompose A.grade a).support

open P202Specs.SingularChains CategoryTheory DeRham Integration Layers Compare
variable (J : Integral S)

lemma integrate_sub (a b : Form P E n) (c : Cn E n) :
    integrate P J (a-b) c = integrate P J a c - integrate P J b c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]; abel
  | single s k => simp [integrate,Finsupp.linearCombination_single,smul_sub]

lemma homotopy_diff {f g : C(E,D)} (H : ContinuousMap.Homotopy f g)
    (a : Form P D n) (ha : (Alg P D).d a.val = 0) :
    ∃ b, (Alg P E).d b = (pull P g).toAlgHom a.val - (pull P f).toAlgHom a.val := by
  obtain ⟨J,hJ⟩ := (DeRham.comparisonTheorem P).1
  let T := P202.PrismHomotopy.chainPrism ℤ ℤ
    (X := TopCat.of E) (Y := TopCat.of D) (g := TopCat.ofHom g) (f := TopCat.ofHom f) H
  let z := res P g n a - res P f n a
  have hz : (Alg P E).d z.val = 0 := by
    change (Alg P E).d ((pull P g).toAlgHom a.val - (pull P f).toAlgHom a.val) = 0
    rw [map_sub,← (pull P g).chain,← (pull P f).chain,ha,map_zero,map_zero,sub_self]
  have ev (c : Cn E n) :
      integrate P J z c = integrate P J a (dNext n T.hom c) := by
    have h := T.comm n
    rw [prevD_eq _ (show (ComplexShape.down ℕ).Rel (n+1) n by simp)] at h
    have hc : push g n c = dNext n T.hom c +
        boundary ℤ ℤ (TopCat.of D) n (T.hom n (n+1) c) + push f n c :=
      ConcreteCategory.congr_hom h c
    unfold z
    rw [integrate_sub,integrate_pull,integrate_pull,hc,map_add,map_add,
      ← stokes_chain P J hJ a 0 ha,integrate_zero,add_zero,add_sub_cancel_right]
  cases n with
  | zero =>
    obtain ⟨F,_,hF,_,_,_,_,_,_,h⟩ := (DeRham.comparisonTheorem P).2 J hJ
    have h0 : values P F 0 z = 0 := by
      rw [← co_int P J z F (hF _ _ z)]
      funext s
      change integrate P J z (Finsupp.single s 1) = 0
      rw [ev,dNext_eq_zero _ _ (by simp)]
      exact map_zero _
    have he := (h _ (absSub (sing E))).1.1 z (restrictEmpty P _ z) (Subtype.ext hz) h0
    exact ⟨0,(map_zero _).trans (congrArg Subtype.val he.symm)⟩
  | succ k =>
    obtain ⟨b,hb⟩ := exact_cochain P J hJ z hz
      ((integrate P J a).comp (T.hom k (k+1)).hom) (fun c => by
        rw [ev,dNext_eq _ (show (ComplexShape.down ℕ).Rel (k+1) k by simp)]
        rfl)
    exact ⟨b.val,hb⟩

lemma homotopy_cycle {f g : C(E,D)} (H : ContinuousMap.Homotopic f g)
    (a : Alg P D) (ha : (Alg P D).d a = 0) :
    ∃ b, (Alg P E).d b = (pull P g).toAlgHom a - (pull P f).toAlgHom a := by
  obtain ⟨H⟩ := H
  refine cycle_induction (Alg P D) (fun x => ∃ b, (Alg P E).d b =
    (pull P g).toAlgHom x - (pull P f).toAlgHom x) ⟨0,by simp⟩ ?_
      (fun _ x h => homotopy_diff P H x h) a ha
  rintro x y ⟨b,hb⟩ ⟨c,hc⟩
  exact ⟨b+c,by rw [map_add,hb,hc,map_add,map_add]; abel⟩

lemma composite_cycle (f : C(E,D)) (g : C(D,E))
    (h : ContinuousMap.Homotopic (ContinuousMap.id _) (g.comp f))
    (a : Alg P E) (ha : (Alg P E).d a = 0) :
    ∃ b, (Alg P E).d b = (pull P f).toAlgHom ((pull P g).toAlgHom a) - a := by
  rw [pull_comp]
  obtain ⟨b,hb⟩ := homotopy_cycle P h a ha
  exact ⟨b,by rw [hb, show (pull P (ContinuousMap.id E)).toAlgHom a = a from
    (C5_11.spaceLaws P).1 _ _]⟩

lemma homotopy_quasi (f : C(E,D)) (g : C(D,E))
    (h : ContinuousMap.Homotopic (ContinuousMap.id _) (g.comp f))
    (k : ContinuousMap.Homotopic (ContinuousMap.id _) (f.comp g)) :
    (pull P f).IsQuasiIso := by
  rw [quasi_iff]
  simp only [IsoH,Submodule.mem_top,true_implies,true_and,Submodule.mem_bot,
    sub_eq_zero,AlgHom.toLinearMap_apply]
  constructor
  · intro a ha y hy
    obtain ⟨b,hb⟩ := composite_cycle P g f k a ha
    exact ⟨(pull P g).toAlgHom y - b,by rw [map_sub,hb,hy,(pull P g).chain]; abel⟩
  · intro a ha
    obtain ⟨b,hb⟩ := composite_cycle P f g h a ha
    exact ⟨(pull P g).toAlgHom a,by rw [← (pull P g).chain,ha,map_zero],
      -b,by rw [map_neg,hb]; abel⟩

lemma flatClosed (U : Flat A ι m) (v : Lambda (V ι m)) : U.T.d (U.j v) = 0 := by
  have gen (j : ℕ) (x : V ι m j) : U.T.d (U.j (generator (V ι m) j x)) = 0 := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add _ _ h k => rw [map_add,map_add,map_add,h,k,add_zero]
    | single i q =>
      obtain ⟨i,rfl⟩ := i
      rw [show Finsupp.single (⟨i,rfl⟩ : {_i : ι // j = j}) q =
        q • Finsupp.single ⟨i,rfl⟩ (1 : ℚ) by simp,map_smul,map_smul,map_smul]
      change q • U.T.d (U.j (letterAt j i)) = 0
      simp [U.twist]
  let := (HFreeAlgebra.grading (V ι m)).1.some
  induction v using DirectSum.Decomposition.inductionOn (lambdaGrade (V ι m)) with
  | zero => simp
  | add _ _ h k => rw [map_add,map_add,h,k,add_zero]
  | @homogeneous i v =>
    have hv := v.property
    generalize (v : Lambda (V ι m)) = y at *
    clear v
    induction hv using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ h k => rw [map_add,map_add,h,k,add_zero]
    | smul _ _ _ h => rw [map_smul,map_smul,h,smul_zero]
    | mem w hw =>
      change Monomial _ _ _ at hw
      induction hw with
      | unit => rw [map_one,U.T.d_one]
      | cons i x _ h => rw [map_mul,U.T.leibniz,gen,h,zero_mul,mul_zero,zero_add]

lemma free_total (p : C(E,D)) (x : D) (U : Flat A ι m)
    (F : CDGA.Hom U.T (Alg P E))
    (q : (pull P (incl {z | p z = x})).IsQuasiIso)
    (free : FreeOnFiber P p x (F.toAlgHom.comp U.j)) :
    IsoH 0 (Alg P E).d (F.toAlgHom.comp U.j).toLinearMap ⊤ ⊥ ⊤ ⊥ := by
  let j := F.toAlgHom.comp U.j
  let f := pull P (incl {z | p z = x})
  have closed v : (Alg P E).d (j v) = 0 := by
    rw [show j v = F.toAlgHom (U.j v) from rfl,← F.chain,flatClosed,map_zero]
  have a := free.2
  have b := (quasi_iff f).mp q
  change IsoH 0 _ (f.toAlgHom.comp j).toLinearMap ⊤ ⊥ ⊤ ⊥ at a
  change IsoH 0 _ j.toLinearMap ⊤ ⊥ ⊤ ⊥
  simp only [IsoH,Submodule.mem_top,true_implies,true_and,Submodule.mem_bot,sub_eq_zero,
    AlgHom.toLinearMap_apply,LinearMap.zero_apply,AlgHom.comp_apply] at a b ⊢
  constructor
  · intro v y hy
    exact a.1 v (f.toAlgHom y) (by rw [hy,f.chain])
  · intro y hy
    obtain ⟨v,z,hz⟩ := a.2 (f.toAlgHom y) (by rw [← f.chain,hy,map_zero])
    exact ⟨v,b.1 (y-j v) (by rw [map_sub,hy,closed,sub_zero]) z (by rw [map_sub,hz])⟩

def second (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] : C(X × Y,Y) :=
  ⟨Prod.snd,continuous_snd⟩
def first (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] : C(X × Y,X) :=
  ⟨Prod.fst,continuous_fst⟩

/-- Ordinary Künneth with the first factor freely generated in positive
degree by finitely many specified closed forms. -/
def ProductComparison : Prop :=
  ∀ {S : SimplexSystem} (P : PolynomialForms.{u} S)
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (ι : Type) [Fintype ι] (r : ℕ)
    (j : Lambda (V ι (r+1)) →ₐ[ℚ] Alg P X),
    (∀ n v, v ∈ lambdaGrade (V ι (r+1)) n → j v ∈ (Alg P X).grade n) →
    (∀ v, (Alg P X).d (j v) = 0) →
    IsoH 0 (Alg P X).d j.toLinearMap ⊤ ⊥ ⊤ ⊥ →
    ∀ (T : Flat (Alg P Y) ι (r+1)) (G : CDGA.Hom T.T (Alg P (X × Y))),
    (∀ a, G.toAlgHom (T.l.toAlgHom a) = (pull P (second X Y)).toAlgHom a) →
    (∀ v, G.toAlgHom (T.j v) = (pull P (first X Y)).toAlgHom (j v)) →
    G.IsQuasiIso

lemma via_product (h : ProductComparison.{u}) {X Y Z : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [Fintype ι] (j : Lambda (V ι (m+1)) →ₐ[ℚ] Alg P X)
    (grade : ∀ n v, v ∈ lambdaGrade (V ι (m+1)) n → j v ∈ (Alg P X).grade n)
    (closed : ∀ v, (Alg P X).d (j v) = 0)
    (free : IsoH 0 (Alg P X).d j.toLinearMap ⊤ ⊥ ⊤ ⊥)
    (T : Flat (Alg P Y) ι (m+1)) (F : CDGA.Hom T.T (Alg P Z))
    (f : C(Z,X × Y)) (q : (pull P f).IsQuasiIso)
    (fl : ∀ a, F.toAlgHom (T.l.toAlgHom a) = (pull P ((second X Y).comp f)).toAlgHom a)
    (fj : ∀ v, F.toAlgHom (T.j v) = (pull P ((first X Y).comp f)).toAlgHom (j v)) :
    F.IsQuasiIso := by
  let l := pull P (second X Y)
  let k := pull P (first X Y)
  obtain ⟨G,gl,gj⟩ := extension_map T l
    (fun i => ⟨k.toAlgHom (j (letterAt (m+1) i)),k.graded (grade _ _
      (by
        apply Submodule.subset_span
        have hm := Monomial.cons (V := V ι (m+1)) (m+1) (Finsupp.single ⟨i,rfl⟩ 1) Monomial.unit
        rw [mul_one] at hm
        exact hm))⟩)
    (fun i => by simp only [← k.chain,closed,map_zero,Submodule.coe_zero])
  have eq : G.toAlgHom.comp T.j = k.toAlgHom.comp j := letters_ext (A := Alg P (X × Y)) gj
  have qG := h P ι m j grade closed free T G gl (fun v => DFunLike.congr_fun eq v)
  have same : F.toAlgHom = (pull P f).toAlgHom.comp G.toAlgHom := by
    apply ext_alg T
    · intro a; rw [fl,AlgHom.comp_apply,gl]; exact (pull_comp P _ _ _).symm
    · intro i; rw [fj,AlgHom.comp_apply,gj]; exact (pull_comp P _ _ _).symm
  have onH : F.onCohomology = (pull P f).onCohomology.comp G.onCohomology := by
    apply AlgHom.ext
    intro a
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
    change Ideal.Quotient.mk _ (F.onCycles b) =
      Ideal.Quotient.mk _ ((pull P f).onCycles (G.onCycles b))
    exact congrArg (Ideal.Quotient.mk _) (Subtype.ext (DFunLike.congr_fun same b.val))
  unfold CDGA.Hom.IsQuasiIso
  rw [onH]
  change Function.Bijective ((pull P f).onCohomology ∘ G.onCohomology)
  unfold CDGA.Hom.IsQuasiIso at q qG
  exact Function.Bijective.comp q qG

def graphAll (p : C(E,D)) : C(E,E × D) := ⟨fun z => (z,p z),continuous_id.prodMk p.continuous⟩

lemma graphAll_quasi [Generated E] [Generated D] (e : D ≃ₜ Cube n) (p : C(E,D))
    (hp : C1_5.Spec.IsHurewiczFibration.{u,u,u} p) :
    (pull P (graphAll p)).IsQuasiIso := by
  obtain ⟨L,h0,h1,hs⟩ := moveToFiber e p hp
  let g : C(E × D,E) := ⟨fun z => L (z,1),by fun_prop⟩
  apply homotopy_quasi P _ g
  · exact ⟨{
      toFun := fun z => L ((z.2,p z.2),z.1)
      continuous_toFun := by fun_prop
      map_zero_left := fun z => h0 _
      map_one_left := fun _ => rfl }⟩
  · exact ⟨{
      toFun := fun z => (L (z.2,z.1),z.2.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun z => Prod.ext (h0 _) rfl
      map_one_left := fun z => Prod.ext rfl (h1 z).symm }⟩

theorem reduceToProduct (h : ProductComparison.{u}) : Spec.diskComparison.{u} := by
  apply reduceToAbsolute
  intro S P D E _ _ _ _ n e p hp x ι _ r Z U L F H fl hl hj free
  let j := F.toAlgHom.comp U.j
  have grade : ∀ i v, v ∈ lambdaGrade (V ι (r+1)) i → j v ∈ (Alg P E).grade i :=
    fun i v hv => F.graded (U.graded i v hv)
  have closed (v) : (Alg P E).d (j v) = 0 := by
    change (Alg P E).d (F.toAlgHom (U.j v)) = 0
    rw [← F.chain,flatClosed,map_zero]
  obtain ⟨g,hg,kg⟩ := fiberEquivalence e p hp x
  have allFree := free_total P p x U F (homotopy_quasi P _ g hg kg) free
  constructor
  · apply via_product P h j grade closed allFree U F (graphAll p) (graphAll_quasi P e p hp) fl
    intro v
    exact ((C5_11.spaceLaws P).1 (TopCat.of E) (j v)).symm
  · obtain ⟨s,hs,ks⟩ := graphEquivalence e p hp Z
    exact via_product P h j grade closed allFree L H (graph p Z)
      (homotopy_quasi P _ s hs ks) hl hj

def classes (A : CDGA.{u}) := Ideal.Quotient.mkₐ ℚ A.boundaries

def cross {R : Type*} [Ring R] [Algebra ℚ R]
    (l : A.Cohomology →ₐ[ℚ] B.Cohomology) (j : R →ₐ[ℚ] B.Cohomology) :
    A.Cohomology ⊗[ℚ] R →ₗ[ℚ] B.Cohomology :=
  (LinearMap.mul' ℚ _).comp (TensorProduct.map l.toLinearMap j.toLinearMap)

def cycleMap {R : Type*} [Ring R] [Algebra ℚ R]
    (j : R →ₐ[ℚ] A) (h : ∀ v, A.d (j v) = 0) : R →ₐ[ℚ] A.Cohomology :=
  (classes A).comp (j.codRestrict A.cycles h)

lemma cycles_split (A : CDGA.{u}) :
    ∃ s : A →ₗ[ℚ] A, ∀ a, A.d (a - s (A.d a)) = 0 := by
  obtain ⟨f,hf⟩ := A.d.rangeRestrict.exists_rightInverse_of_surjective A.d.range_rangeRestrict
  obtain ⟨g,hg⟩ := (LinearMap.range A.d).subtype.exists_leftInverse_of_injective
    (LinearMap.range A.d).ker_subtype
  refine ⟨f.comp g,fun a => ?_⟩
  have e := DFunLike.congr_fun hg (A.d.rangeRestrict a)
  change g (A.d a) = A.d.rangeRestrict a at e
  rw [map_sub,LinearMap.comp_apply,e,sub_eq_zero]
  exact (congrArg Subtype.val (DFunLike.congr_fun hf (A.d.rangeRestrict a))).symm

lemma pure_cycle_induction (U : Flat A ι m) (Q : U.T → Prop)
    (add : ∀ x y, Q x → Q y → Q (x+y))
    (pure : ∀ a, A.d a = 0 → ∀ v, Q (U.l.toAlgHom a * U.j v))
    (x : U.T) (hx : U.T.d x = 0) : Q x := by
  obtain ⟨s,hs⟩ := cycles_split A
  let S : U.T →ₗ[ℚ] U.T := U.e.toLinearMap.comp
    ((TensorProduct.map s LinearMap.id).comp U.e.symm.toLinearMap)
  have act (a v) : S (U.l.toAlgHom a * U.j v) = U.l.toAlgHom (s a) * U.j v := by
    rw [← U.pure]
    simp [S,← U.pure]
  suffices h : ∀ y, Q (y - S (U.T.d y)) by simpa [hx] using h x
  intro y
  obtain ⟨z,rfl⟩ := U.e.surjective y
  induction z using TensorProduct.inductionOn with
  | add _ _ h k =>
    rw [map_add,map_add,map_add,add_sub_add_comm]
    exact add _ _ h k
  | tmul a v =>
    rw [U.pure,U.T.leibniz,flatClosed,mul_zero,add_zero,← U.l.chain,act,← sub_mul,← map_sub]
    exact pure _ (hs a) v

def flatCross (U : Flat A ι m) :=
  cross U.l.onCohomology (cycleMap (A := U.T) U.j (flatClosed U))

lemma flatCross_surjective (U : Flat A ι m) : Function.Surjective (flatCross U) := by
  intro c
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective c
  let Q (x : U.T) := ∃ h : U.T.d x = 0, ∃ t, flatCross U t = classes U.T ⟨x,h⟩
  suffices Q a.val by
    obtain ⟨_,t,ht⟩ := this
    exact ⟨t,ht⟩
  refine pure_cycle_induction U Q ?_ ?_ a.val a.property
  · rintro x y ⟨hx,v,hv⟩ ⟨hy,w,hw⟩
    refine ⟨by rw [map_add,hx,hy,zero_add],v+w,?_⟩
    rw [map_add,hv,hw,← map_add]
    rfl
  · intro x hx v
    refine ⟨by rw [U.T.leibniz,← U.l.chain,hx,map_zero,flatClosed,zero_mul,mul_zero,zero_add],
      (classes A ⟨x,hx⟩) ⊗ₜ[ℚ] v,?_⟩
    change (classes U.T (U.l.onCycles ⟨x,hx⟩)) *
      (classes U.T ⟨U.j v,flatClosed U v⟩) = _
    rw [← map_mul]
    rfl

lemma cycleMap_bijective {R : Type*} [Ring R] [Algebra ℚ R]
    (j : R →ₐ[ℚ] A) (h : ∀ v, A.d (j v) = 0)
    (q : IsoH 0 A.d j.toLinearMap ⊤ ⊥ ⊤ ⊥) :
    Function.Bijective (cycleMap (A := A) j h) := by
  simp only [IsoH,Submodule.mem_top,true_implies,true_and,Submodule.mem_bot,sub_eq_zero,
    AlgHom.toLinearMap_apply,LinearMap.zero_apply] at q
  constructor
  · intro x y he
    have hz := sub_eq_zero.mpr he
    rw [← map_sub] at hz
    obtain ⟨b,hb⟩ := (Ideal.Quotient.eq_zero_iff_mem.mp hz : ∃ b, A.d b = j (x-y))
    obtain ⟨_,eq⟩ := q.1 (x-y) b hb.symm
    exact sub_eq_zero.mp eq
  · intro x
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨a,b,hb⟩ := q.2 z.val z.property
    refine ⟨a,?_⟩
    symm
    apply Ideal.Quotient.eq.mpr
    exact ⟨b,hb.symm⟩

def PLKunneth : Prop :=
  ∀ {S : SimplexSystem} (P : PolynomialForms.{u} S)
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (ι : Type) [Fintype ι] (r : ℕ)
    (j : Lambda (V ι (r+1)) →ₐ[ℚ] Alg P X)
    (h : ∀ v, (Alg P X).d (j v) = 0),
    (∀ n v, v ∈ lambdaGrade (V ι (r+1)) n → j v ∈ (Alg P X).grade n) →
    Function.Bijective (cycleMap (A := Alg P X) j h) →
    Function.Bijective (cross (pull P (second X Y)).onCohomology
      (pull P (first X Y)).onCohomology)

set_option synthInstance.maxHeartbeats 120000 in
theorem reduceToKunneth (h : PLKunneth.{u}) : Spec.diskComparison.{u} := by
  apply reduceToProduct
  intro S P X Y _ _ ι _ r j grade closed free T G gl gj
  have bj := cycleMap_bijective (A := Alg P X) j closed free
  let e := LinearEquiv.ofBijective (cycleMap (A := Alg P X) j closed).toLinearMap bj
  let d := TensorProduct.congr (LinearEquiv.refl ℚ (Alg P Y).Cohomology) e
  let c := cross (pull P (second X Y)).onCohomology (pull P (first X Y)).onCohomology
  have bc : Function.Bijective c := h P ι r j closed grade bj
  have sq (x) : G.onCohomology (flatCross T x) = c (d x) := by
    induction x using TensorProduct.inductionOn with
    | add _ _ ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
    | tmul a v =>
      obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective a
      change G.onCohomology (classes T.T (T.l.onCycles z) *
        classes T.T ⟨T.j v,flatClosed T v⟩) =
        classes (Alg P (X × Y)) ((pull P (second X Y)).onCycles z) *
        classes (Alg P (X × Y)) ((pull P (first X Y)).onCycles ⟨j v,closed v⟩)
      rw [map_mul]
      exact congrArg₂ (· * ·)
        (congrArg (classes (Alg P (X × Y))) (Subtype.ext (gl z.val)))
        (congrArg (classes (Alg P (X × Y))) (Subtype.ext (gj v)))
  constructor
  · intro a b he
    obtain ⟨x,rfl⟩ := flatCross_surjective T a
    obtain ⟨y,rfl⟩ := flatCross_surjective T b
    rw [sq,sq] at he
    exact congrArg (flatCross T) (d.injective (bc.1 he))
  · intro a
    obtain ⟨b,rfl⟩ := bc.2 a
    obtain ⟨x,rfl⟩ := d.surjective b
    exact ⟨_,sq x⟩

lemma zero_proj_d (A : CDGA.{u}) (x : A) :
    GradedAlgebra.proj A.grade 0 (A.d x) = 0 := by
  induction x using DirectSum.Decomposition.inductionOn A.grade with
  | zero => simp
  | add _ _ h k => rw [map_add,map_add,h,k,add_zero]
  | @homogeneous i a =>
    exact DirectSum.decompose_of_mem_ne _ (A.degree a.property) (Nat.succ_ne_zero i)

lemma finite_cohomology [Fintype ι] (j : Lambda (V ι (m+1)) →ₐ[ℚ] A)
    (h : ∀ v, A.d (j v) = 0)
    (gr : ∀ n v, v ∈ lambdaGrade (V ι (m+1)) n → j v ∈ A.grade n)
    (bj : Function.Bijective (cycleMap (A := A) j h)) (n : ℕ) :
    FiniteDimensional ℚ (A.cohomologyGrade n) := by
  classical
  let W := V ι (m+1)
  have : IsEmpty {_i : ι // 0 = m+1} := ⟨fun x => Nat.zero_ne_add_one m x.property⟩
  let := (HFreeAlgebra.grading W).1.some
  have : FiniteDimensional ℚ (lambdaGrade W n) :=
    HFreeAlgebra.finitePieces W (by unfold W V; infer_instance)
      (fun i => by unfold W V; infer_instance) n
  let f := cycleMap (A := A) j h
  let l : ↥(lambdaGrade W n) →ₗ[ℚ] ↥(A.cohomologyGrade n) :=
    (f.toLinearMap.comp (lambdaGrade W n).subtype).codRestrict _ (fun v =>
      ⟨⟨j v.val,h _⟩,gr n _ v.property,rfl⟩)
  refine Module.Finite.of_surjective l ?_
  rintro ⟨_,z,hz,rfl⟩
  change z.val ∈ A.grade n at hz
  obtain ⟨v,hv⟩ := bj.2 (classes A z)
  obtain ⟨b,hb⟩ := (Ideal.Quotient.eq.mp hv : ∃ b, A.d b = j v - z.val)
  change A.d b = j v - z.val at hb
  have pj : j (GradedAlgebra.proj (lambdaGrade W) n v) = GradedAlgebra.proj A.grade n (j v) := by
    clear hv hb
    induction v using DirectSum.Decomposition.inductionOn (lambdaGrade W) with
    | zero => simp
    | add _ _ ha hc => rw [map_add,map_add,map_add,map_add,ha,hc]
    | @homogeneous i a =>
      by_cases e : i = n
      · subst i
        simp only [GradedAlgebra.proj_apply,DirectSum.decompose_of_mem_same _ a.property,
          DirectSum.decompose_of_mem_same _ (gr _ _ a.property)]
      · simp only [GradedAlgebra.proj_apply,DirectSum.decompose_of_mem_ne _ a.property e,
          DirectSum.decompose_of_mem_ne _ (gr _ _ a.property) e,map_zero]
  refine ⟨DirectSum.decompose (lambdaGrade W) v n,Subtype.ext ?_⟩
  apply Ideal.Quotient.eq.mpr
  change ∃ a, A.d a = j (GradedAlgebra.proj (lambdaGrade W) n v) - z.val
  rw [pj, ← show GradedAlgebra.proj A.grade n (A.d b) = GradedAlgebra.proj A.grade n (j v) - z.val by
    rw [hb,map_sub,show GradedAlgebra.proj A.grade n z.val = z.val from
      DirectSum.decompose_of_mem_same _ hz]]
  cases n with
  | zero => exact ⟨0,by rw [map_zero,zero_proj_d]⟩
  | succ i => exact ⟨_,graded_d A i b⟩
end JointTopology.Homotopy.HHirschDisk
end

noncomputable section
universe u
open CategoryTheory Opposite HomologicalComplex
open scoped Simplicial TensorProduct DirectSum
namespace JointTopology.Homotopy.HHirschDisk.Bridge
open PL Layers Compare DeRham HUniversalPrimitive.Spec
open P202Specs.CupProduct P202.CupProduct P202Specs.CohomologyPairs
open Top03Specs.AbsoluteProductAlgebra (cupRing)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000
variable {S : SimplexSystem} (P : PolynomialForms.{u} S)
  {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {n p q : ℕ}

abbrev K (X : Type u) [TopologicalSpace X] := TopCat.toSSet.obj (TopCat.of X)
abbrev L (X : Type u) [TopologicalSpace X] := absSub (K X)
abbrev Z (X : Type u) [TopologicalSpace X] (n : ℕ) :=
  (ordinaryCochains ℚ ℚ (TopCat.of X)).cycles (n : ℤ)
abbrev Hs (X : Type u) [TopologicalSpace X] := H ℚ (TopCat.of X)
abbrev cl (X : Type u) [TopologicalSpace X] (n : ℕ) := classMap ℚ (TopCat.of X) n

def ev (X : Type u) [TopologicalSpace X] := (SimpCochain.singular (TopCat.of X)).choose

lemma ev_delta (a : Cochain ℚ (TopCat.of X) n) :
    ev X (n+1) (delta ℚ (TopCat.of X) n a) = δc (L X) n (ev X n a) :=
  (SimpCochain.singular (TopCat.of X)).choose_spec.2.1 n a

def readZ (X : Type u) [TopologicalSpace X] (n : ℕ) : Z X n →ₗ[ℚ] SimpCochain.C (L X) n :=
  (ev X n).toLinearMap.comp (cocycleValueLinear ℚ (TopCat.of X) n)

lemma read_closed (a : Z X n) : δc (L X) n (readZ X n a) = 0 := by
  change δc _ _ (ev X n (cocycleValue ℚ _ n a)) = 0
  rw [← ev_delta,cocycleValue_delta,map_zero]

lemma class_zero (a : Z X n) :
    cl X n a = 0 ↔ Boundary (L X) n (readZ X n a).val := by
  cases n with
  | zero =>
    refine (homologyπ_eq_zero_iff_zero ℚ (TopCat.of X) a).trans ?_
    change a = 0 ↔ (readZ X 0 a).val = 0
    constructor
    · rintro rfl; rw [map_zero]; rfl
    · intro ha
      apply cocycleValue_injective ℚ (TopCat.of X) 0
      apply (ev X 0).injective
      change readZ X 0 a = readZ X 0 0
      rw [map_zero]
      exact Subtype.ext ha
  | succ k =>
    refine (homologyπ_eq_zero_iff_positive ℚ (TopCat.of X) k a).trans ?_
    constructor
    · rintro ⟨b,hb⟩
      exact ⟨ev X k b,congrArg Subtype.val (by rw [← ev_delta,hb]; rfl)⟩
    · rintro ⟨b,hb⟩
      refine ⟨(ev X k).symm b,(ev X _).injective ?_⟩
      rw [ev_delta,LinearEquiv.apply_symm_apply]
      exact Subtype.ext hb.symm

lemma read_pull (f : C(X,Y)) (a : Z Y n) :
    ∃ b : Z X n, cl X n b = hPullback ℚ (TopCat.ofHom f) n (cl Y n a) ∧
      (readZ X n b).val = (readZ Y n a).val ∘ (TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋n⦌) := by
  refine ⟨cyclesMap ((ordinaryCochainFunctor ℚ ℚ).map (TopCat.ofHom f).op) (n : ℤ) a,
    (hPullback_homologyπ ℚ _ _ _).symm,?_⟩
  funext s
  change (ev X n (cocycleValue ℚ _ n _)).val s =
    (ev Y n (cocycleValue ℚ _ n a)).val _
  rw [cocycleValue_pullback]
  unfold ev
  rw [(SimpCochain.singular (TopCat.of X)).choose_spec.1,
    (SimpCochain.singular (TopCat.of Y)).choose_spec.1]
  change cocycleValue ℚ _ n a (((P202Specs.SingularChains.chainMap ℚ ℚ
    (TopCat.ofHom f)).f n).hom (Finsupp.single s 1)) = _
  rw [P202.SingularChains.chainMap_single]

lemma read_mul (a : Z X p) (b : Z X q) :
    ∃ c : Z X (p+q), cl X (p+q) c =
      ((cupRing ℚ).ring (TopCat.of X)).product p q (cl X p a) (cl X q b) ∧
      (readZ X (p+q) c).val =
        SimpCochain.cup (X := K X) (readZ X p a).val (readZ X q b).val := by
  obtain ⟨c,hc,h⟩ := ((cupRing ℚ).ring (TopCat.of X)).represents p q a b
  refine ⟨c,h.symm,?_⟩
  change (ev X (p+q) (cocycleValue ℚ _ _ c)).val = _
  rw [hc]
  exact (SimpCochain.singular (TopCat.of X)).choose_spec.2.2 _ _ _ _

/-- The parts of the de Rham comparison used for the absolute cross product. -/
structure IntegrationData where
  G : Transform P
  chain : ∀ n X a, (G (n+1) X (df P n X a)).val = δc (absSub X) n (G n X a).val
  nat : ∀ {X Y : SSet.{u}} (i : X ⟶ Y) n a, G n X (fp P n i a) = cp n i (G n Y a)
  iso : ∀ X, ClassIso P G (absSub X)
  prod : ∀ X, DeRham.Products P G (absSub X)

variable {P} (d : IntegrationData P)

abbrev vals (a : Form P X n) := values P d.G n (K := K X) a

/-- A closed form representing a prescribed singular cohomology class. The
chosen singular cocycle agrees with integration on every simplex. -/
def Rep (a : Form P X n) (x : Hs X n) : Prop :=
  df P n (K X) a = 0 ∧ ∃ z : Z X n, cl X n z = x ∧ (readZ X n z).val = vals d a

lemma realize (a : Form P X n) (ha : df P n (K X) a = 0) :
    ∃ x, Rep d a x := by
  let c := (d.G n (K X) a).val
  let b := (ev X n).symm c
  have hb : delta ℚ (TopCat.of X) n b = 0 := by
    apply (ev X (n+1)).injective
    rw [ev_delta,LinearEquiv.apply_symm_apply,map_zero]
    unfold c
    rw [← d.chain,ha,map_zero]
    rfl
  let z := cycleOfCochain ℚ (TopCat.of X) n b hb
  refine ⟨_,ha,z,rfl,?_⟩
  change (ev X n (cocycleValue ℚ _ n z)).val = c.val
  unfold z b
  rw [cocycleValue_cycleOfCochain,LinearEquiv.apply_symm_apply]

lemma lift_class (x : Hs X n) : ∃ a, Rep d a x := by
  obtain ⟨z,rfl⟩ := classMap_surjective ℚ (TopCat.of X) n x
  have aux (a : Form P X n) (ha : df P n (K X) a = 0)
      (h : Boundary (L X) n (vals d a - (readZ X n z).val)) :
      ∃ a, Rep d a (cl X n z) := by
    obtain ⟨_,_,b,rfl,hb⟩ := realize d a ha
    have eq : cl X n (b-z) = 0 := by
      apply (class_zero _).mpr
      rw [map_sub]
      change Boundary _ _ ((readZ X n b).val - _)
      rw [hb]
      exact h
    rw [map_sub,sub_eq_zero] at eq
    exact ⟨a,ha,b,eq,hb⟩
  cases n with
  | zero =>
    obtain ⟨a,_,ha,h⟩ := (d.iso (K X)).2.1 _ (read_closed z)
    exact aux a ha (sub_eq_zero.mpr h)
  | succ k =>
    obtain ⟨a,b,_,ha,h⟩ := (d.iso (K X)).2.2.2 k _ (read_closed z)
    exact aux a ha ⟨b,h⟩

lemma sub_rep {a b : Form P X n} {x y : Hs X n} (ha : Rep d a x) (hb : Rep d b y) :
    Rep d (a-b) (x-y) := by
  obtain ⟨ca,z,rfl,hz⟩ := ha
  obtain ⟨cb,w,rfl,hw⟩ := hb
  refine ⟨by rw [map_sub,ca,cb,sub_zero],z-w,map_sub _ _ _,?_⟩
  rw [map_sub]
  unfold vals values at *
  rw [map_sub]
  exact congrArg₂ (· - ·) hz hw

lemma add_rep {a b : Form P X n} {x y : Hs X n} (ha : Rep d a x) (hb : Rep d b y) :
    Rep d (a+b) (x+y) := by
  obtain ⟨ca,z,rfl,hz⟩ := ha
  obtain ⟨cb,w,rfl,hw⟩ := hb
  refine ⟨by rw [map_add,ca,cb,zero_add],z+w,map_add _ _ _,?_⟩
  rw [map_add]
  unfold vals values at *
  rw [map_add]
  exact congrArg₂ (· + ·) hz hw

def pc (a : Form P X n) (h : df P n (K X) a = 0) : (Alg P X).Cohomology :=
  classes (Alg P X) ⟨a.val,congrArg Subtype.val h⟩

/-- Exactness is detected in the total algebra. Project a primitive to the
preceding degree, using the zero projection of every boundary in degree zero. -/
lemma class_exact {a : Form P X n} {x : Hs X n} (ha : Rep d a x) :
    pc a ha.1 = 0 ↔ x = 0 := by
  obtain ⟨ca,z,rfl,hz⟩ := ha
  change pc a ca = 0 ↔ cl X n z = 0
  rw [class_zero,hz]
  constructor
  · intro hx
    obtain ⟨b,hb⟩ := (Ideal.Quotient.eq_zero_iff_mem.mp hx :
      ∃ b, (Alg P X).d b = a.val)
    change (Alg P X).d b = a.val at hb
    cases n with
    | zero =>
      have az : a = 0 := by
        apply Subtype.ext
        have e := zero_proj_d (Alg P X) b
        rw [hb,GradedAlgebra.proj_apply,DirectSum.decompose_of_mem_same _ a.property] at e
        exact e
      change vals d a = 0
      rw [az]
      unfold vals values
      rw [map_zero]
      rfl
    | succ k =>
      let c : Form P X k := DirectSum.decompose (Alg P X).grade b k
      have hc : df P k (K X) c = a := by
        apply Subtype.ext
        change (Alg P X).d (GradedAlgebra.proj (Alg P X).grade k b) = a.val
        rw [graded_d,hb,GradedAlgebra.proj_apply,DirectSum.decompose_of_mem_same _ a.property]
      exact ⟨_,congrArg Subtype.val ((congrArg (fun w => (d.G _ (K X) w).val) hc.symm).trans
        (d.chain _ _ _))⟩
  · intro hx
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change ∃ b, (Alg P X).d b = a.val
    cases n with
    | zero =>
      have e := (d.iso (K X)).1 a (restrictEmpty P _ a) ca hx
      exact ⟨0,(map_zero _).trans (congrArg Subtype.val e.symm)⟩
    | succ k =>
      obtain ⟨c,hc⟩ := hx
      obtain ⟨b,_,hb⟩ := (d.iso (K X)).2.2.1 k a (restrictEmpty P _ a) ca c hc
      exact ⟨b.val,congrArg Subtype.val hb⟩

lemma class_unique {a b : Form P X n} {x : Hs X n} (ha : Rep d a x) (hb : Rep d b x) :
    pc a ha.1 = pc b hb.1 := by
  apply sub_eq_zero.mp
  unfold pc
  rw [← map_sub]
  exact (class_exact d (sub_rep d ha hb)).mpr (sub_self x)

def unpack (x : Hs X n) := pc (lift_class d x).choose (lift_class d x).choose_spec.1

lemma unpack_rep {a : Form P X n} {x : Hs X n} (h : Rep d a x) :
    unpack d x = pc a h.1 := class_unique d (lift_class d x).choose_spec h

/-- Inverse of the integration comparison on classes of a fixed degree. -/
def toPL (X : Type u) [TopologicalSpace X] (n : ℕ) : Hs X n →ₗ[ℚ] (Alg P X).Cohomology :=
  AddMonoidHom.toRatLinearMap {
    toFun := unpack d
    map_zero' := (class_exact d (lift_class d 0).choose_spec).mpr rfl
    map_add' := by
      intro x y
      obtain ⟨a,ha⟩ := lift_class d x
      obtain ⟨b,hb⟩ := lift_class d y
      rw [unpack_rep d (add_rep d ha hb),unpack_rep d ha,unpack_rep d hb]
      unfold pc
      rw [← map_add]
      rfl }

lemma eval_rep {a : Form P X n} {x : Hs X n} (h : Rep d a x) :
    toPL d X n x = pc a h.1 := unpack_rep d h

lemma inj (X : Type u) [TopologicalSpace X] (n : ℕ) :
    Function.Injective (toPL d X n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  exact (class_exact d (lift_class d x).choose_spec).mp hx

lemma homogeneous (x : Hs X n) : toPL d X n x ∈ (Alg P X).cohomologyGrade n := by
  obtain ⟨a,h⟩ := lift_class d x
  rw [eval_rep d h]
  exact ⟨⟨a.val,congrArg Subtype.val h.1⟩,a.property,rfl⟩

lemma natural (f : C(X,Y)) (y : Hs Y n) :
    toPL d X n (hPullback ℚ (TopCat.ofHom f) n y) =
      (pull P f).onCohomology (toPL d Y n y) := by
  obtain ⟨a,ha⟩ := lift_class d y
  have hh : Rep d (res P f n a) (hPullback ℚ (TopCat.ofHom f) n y) := by
    obtain ⟨ca,z,rfl,hz⟩ := ha
    obtain ⟨b,hb,eb⟩ := read_pull f z
    refine ⟨?_,b,hb,?_⟩
    · apply Subtype.ext
      change (Alg P X).d ((pull P f).toAlgHom a.val) = 0
      have e : (Alg P Y).d a.val = 0 := congrArg Subtype.val ca
      rw [← (pull P f).chain,e,map_zero]
    · rw [eb,hz]
      unfold vals values res
      rw [d.nat]
      rfl
  rw [eval_rep d hh,eval_rep d ha]
  rfl

lemma multiply (x : Hs X p) (y : Hs X q) :
    toPL d X (p+q) (((cupRing ℚ).ring (TopCat.of X)).product p q x y) =
      toPL d X p x * toPL d X q y := by
  obtain ⟨a,ha⟩ := lift_class d x
  obtain ⟨b,hb⟩ := lift_class d y
  have hh : Rep d (wedge P a b) (((cupRing ℚ).ring (TopCat.of X)).product p q x y) := by
    obtain ⟨ca,z,rfl,hz⟩ := ha
    obtain ⟨cb,w,rfl,hw⟩ := hb
    obtain ⟨t,ht,et⟩ := read_mul z w
    have hc : df P (p+q) (K X) (wedge P a b) = 0 := by
      apply Subtype.ext
      change (Alg P X).d (a.val * b.val) = 0
      have ea : (Alg P X).d a.val = 0 := congrArg Subtype.val ca
      have eb : (Alg P X).d b.val = 0 := congrArg Subtype.val cb
      rw [(Alg P X).leibniz,ea,eb,zero_mul,mul_zero,zero_add]
    obtain ⟨_,_,v,rfl,hv⟩ := realize d _ hc
    have eq : cl X (p+q) (v-t) = 0 := by
      apply (class_zero _).mpr
      rw [map_sub]
      change Boundary _ _ ((readZ X _ v).val - (readZ X _ t).val)
      rw [hv,et,hz,hw]
      exact d.prod (K X) p q a b ca cb (Or.inl (restrictEmpty P _ a))
    rw [map_sub,sub_eq_zero] at eq
    exact ⟨hc,v,eq.trans ht,hv⟩
  rw [eval_rep d hh,eval_rep d ha,eval_rep d hb]
  unfold pc
  rw [← map_mul]
  rfl

def total (X : Type u) [TopologicalSpace X] :
    HStar ℚ (TopCat.of X) →ₗ[ℚ] (Alg P X).Cohomology :=
  DirectSum.toModule ℚ ℕ _ (toPL d X)

lemma total_of (x : Hs X n) :
    total d X (DirectSum.of (Hs X) n x) = toPL d X n x :=
  DirectSum.toModule_lof ℚ (φ := toPL d X) n x

def part (A : CDGA.{u}) (i : ℕ) : A.cycles →ₗ[ℚ] A.cycles :=
  ((GradedAlgebra.proj A.grade i).comp A.cycles.val.toLinearMap).codRestrict
    A.cycles.toSubmodule (by
      intro z
      change A.d (GradedAlgebra.proj A.grade i z.val) = 0
      rw [graded_d,show A.d z.val = 0 from z.property,map_zero])

lemma part_exact (A : CDGA.{u}) (i : ℕ) (z : A.cycles) (h : classes A z = 0) :
    classes A (part A i z) = 0 := by
  obtain ⟨b,hb⟩ := (Ideal.Quotient.eq_zero_iff_mem.mp h : ∃ b, A.d b = z.val)
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  change ∃ a, A.d a = GradedAlgebra.proj A.grade i z.val
  rw [← hb]
  cases i with
  | zero => exact ⟨0,(map_zero _).trans (zero_proj_d A b).symm⟩
  | succ k => exact ⟨_,graded_d A k b⟩

/-- Recover one component of a finite sum by projecting a representative. -/
lemma component (i : ℕ) (x : HStar ℚ (TopCat.of X)) :
    ∃ z : (Alg P X).cycles, classes (Alg P X) z = total d X x ∧
      classes (Alg P X) (part (Alg P X) i z) = toPL d X i (x i) := by
  induction x using DirectSum.induction_on with
  | zero => exact ⟨0,by rw [map_zero,map_zero],by rw [map_zero,map_zero]; exact (map_zero _).symm⟩
  | add a b h k =>
    obtain ⟨z,hz,ez⟩ := h
    obtain ⟨w,hw,ew⟩ := k
    refine ⟨z+w,by rw [map_add,hz,hw,map_add],?_⟩
    rw [map_add,map_add,ez,ew,← map_add]
    rfl
  | of n x =>
    obtain ⟨a,ha⟩ := lift_class d x
    let z : (Alg P X).cycles := ⟨a.val,congrArg Subtype.val ha.1⟩
    refine ⟨z,?_,?_⟩
    · rw [total_of,eval_rep d ha]; rfl
    · by_cases h : i = n
      · subst n
        have eq : part (Alg P X) i z = z := Subtype.ext
          (DirectSum.decompose_of_mem_same _ a.property)
        rw [eq,DirectSum.of_eq_same,eval_rep d ha]
        rfl
      · have eq : part (Alg P X) i z = 0 := Subtype.ext
          (DirectSum.decompose_of_mem_ne _ a.property (Ne.symm h))
        rw [eq,DirectSum.of_eq_of_ne _ _ _ h,map_zero,map_zero]

lemma total_bijective (X : Type u) [TopologicalSpace X] : Function.Bijective (total d X) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    ext i
    obtain ⟨z,hz,ez⟩ := component d i x
    apply inj d X i
    rw [← ez,part_exact _ _ _ (hz.trans hx)]
    exact (map_zero _).symm
  · intro x
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    let Q (b : Alg P X) := ∃ hb : (Alg P X).d b = 0, ∃ t,
      total d X t = classes (Alg P X) ⟨b,hb⟩
    suffices Q a.val by
      obtain ⟨_,t,ht⟩ := this
      exact ⟨t,ht⟩
    refine cycle_induction (Alg P X) Q ⟨map_zero _,0,?_⟩ ?_ ?_ a.val a.property
    · exact (map_zero _).trans (map_zero (classes (Alg P X))).symm
    · rintro b c ⟨hb,u,hu⟩ ⟨hc,v,hv⟩
      refine ⟨by rw [map_add,hb,hc,zero_add],u+v,?_⟩
      rw [map_add,hu,hv,← map_add]
      rfl
    · intro i b hb
      obtain ⟨v,hv⟩ := realize d b (Subtype.ext hb)
      exact ⟨hb,DirectSum.of (Hs X) i v,(total_of d v).trans (eval_rep d hv)⟩

include d in
lemma finite_degrees (X : Type u) [TopologicalSpace X]
    (h : ∀ n, FiniteDimensional ℚ ((Alg P X).cohomologyGrade n)) :
    ProductsSpec.FiniteDegrees ℚ (TopCat.of X) := by
  intro n
  right
  let := h n
  exact FiniteDimensional.of_injective ((toPL d X n).codRestrict _ (homogeneous d))
    (fun _ _ eq => inj d X n (congrArg Subtype.val eq))

open P202Specs.AlexanderWhitney (Diagonal productSpace)
open Top03Specs.AbsoluteProductAlgebra (Bidegree Grade Total crossTotal crossGrade)

abbrev both (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] :=
  Total ℚ (TopCat.of X) (TopCat.of Y)

abbrev generatorPair (x : Hs X p) (y : Hs Y q) :=
  Top03Specs.AbsoluteProductAlgebra.pure ℚ (TopCat.of X) (TopCat.of Y) p q x y

/-- Forget the total degree and bidegree by sending each summand to the
tensor of the corresponding polynomial cohomology classes. -/
def assemble (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] :
    both X Y →ₗ[ℚ] (Alg P X).Cohomology ⊗[ℚ] (Alg P Y).Cohomology :=
  DirectSum.toModule ℚ ℕ _ fun n =>
    DirectSum.toModule ℚ (Diagonal n) _ fun i =>
      TensorProduct.map (toPL d X i.val.1) (toPL d Y i.val.2)

lemma assemble_pair (x : Hs X p) (y : Hs Y q) :
    assemble d X Y (generatorPair x y) = toPL d X p x ⊗ₜ[ℚ] toPL d Y q y := by
  unfold assemble generatorPair Top03Specs.AbsoluteProductAlgebra.pure
  simp only [← DirectSum.lof_eq_of ℚ,DirectSum.toModule_lof,TensorProduct.map_tmul]

lemma assemble_surj (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] :
    Function.Surjective (assemble d X Y) := by
  intro z
  change z ∈ LinearMap.range (assemble d X Y)
  induction z using TensorProduct.inductionOn with
  | add _ _ h k => exact add_mem h k
  | tmul a b =>
    obtain ⟨x,rfl⟩ := (total_bijective d X).2 a
    obtain ⟨y,rfl⟩ := (total_bijective d Y).2 b
    induction x using DirectSum.induction_on with
    | zero => rw [map_zero,TensorProduct.zero_tmul]; exact zero_mem _
    | add _ _ h k => rw [map_add,TensorProduct.add_tmul]; exact add_mem h k
    | of p x =>
      induction y using DirectSum.induction_on with
      | zero => rw [map_zero,TensorProduct.tmul_zero]; exact zero_mem _
      | add _ _ h k => rw [map_add,TensorProduct.tmul_add]; exact add_mem h k
      | of q y => exact ⟨generatorPair x y,by rw [assemble_pair,total_of,total_of]⟩

lemma both_induction (Q : both X Y → Prop) (h0 : Q 0)
    (hadd : ∀ x y, Q x → Q y → Q (x+y))
    (hpair : ∀ p q (x : Hs X p) (y : Hs Y q), Q (generatorPair x y)) :
    ∀ z, Q z := by
  intro z
  induction z using DirectSum.induction_on with
  | zero => exact h0
  | add _ _ h k => exact hadd _ _ h k
  | of n z =>
    induction z using DirectSum.induction_on with
    | zero => rw [map_zero]; exact h0
    | add _ _ h k => rw [map_add]; exact hadd _ _ h k
    | of i z =>
      obtain ⟨⟨p,q⟩,eq⟩ := i
      change p + q = n at eq
      subst n
      induction z using TensorProduct.inductionOn with
      | add _ _ h k => rw [map_add,map_add]; exact hadd _ _ h k
      | tmul x y => exact hpair p q x y

abbrev cr (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] :=
  crossTotal ℚ (TopCat.of X) (TopCat.of Y)

lemma cr_pair (x : Hs X p) (y : Hs Y q) :
    cr X Y (generatorPair x y) = DirectSum.of (Hs (X × Y)) (p+q)
      (Top03Specs.AbsoluteProductAlgebra.cross ℚ (TopCat.of X) (TopCat.of Y) p q (x ⊗ₜ[ℚ] y)) := by
  unfold cr crossTotal generatorPair Top03Specs.AbsoluteProductAlgebra.pure
  rw [DirectSum.lmap_of]
  unfold crossGrade
  simp only [← DirectSum.lof_eq_of ℚ,DirectSum.toModule_lof]
  rfl

lemma cr_bijective (h : ProductsSpec.FiniteDegrees ℚ (TopCat.of Y)) :
    Function.Bijective (cr X Y) := by
  have b := (JointTopology.Products.fieldCohomology ℚ (TopCat.of X)
    (TopCat.of Y) (Or.inr h)).1
  unfold cr crossTotal
  constructor
  · rw [DirectSum.lmap_injective]
    exact fun i => (b i).1
  · rw [DirectSum.lmap_surjective]
    exact fun i => (b i).2

variable (P) in
abbrev forward (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] :=
  cross (pull P (first X Y)).onCohomology (pull P (second X Y)).onCohomology

lemma compare_cross (z : both X Y) :
    forward P X Y (assemble d X Y z) = total d (X × Y) (cr X Y z) := by
  induction z using both_induction with
  | h0 => simp
  | hadd _ _ h k => rw [map_add,map_add,map_add,map_add,h,k]
  | hpair p q x y =>
    rw [assemble_pair,cr_pair,total_of,JointTopology.Products.crossCup]
    change (pull P (first X Y)).onCohomology (toPL d X p x) *
      (pull P (second X Y)).onCohomology (toPL d Y q y) =
      toPL d (X × Y) (p+q) (((cupRing ℚ).ring (TopCat.of (X × Y))).product p q
        (hPullback ℚ (TopCat.ofHom (first X Y)) p x)
        (hPullback ℚ (TopCat.ofHom (second X Y)) q y))
    rw [multiply,natural,natural]

include d in
/-- The composite with assemble is bijective by singular Künneth. Surjectivity
of assemble alone now suffices to transport bijectivity to the cross product. -/
lemma forward_bijective (h : ProductsSpec.FiniteDegrees ℚ (TopCat.of Y)) :
    Function.Bijective (forward P X Y) := by
  have b := total_bijective d (X × Y)
  have e := cr_bijective (X := X) h
  constructor
  · intro v w hv
    obtain ⟨x,rfl⟩ := assemble_surj d X Y v
    obtain ⟨y,rfl⟩ := assemble_surj d X Y w
    rw [compare_cross,compare_cross] at hv
    exact congrArg _ (e.1 (b.1 hv))
  · intro z
    obtain ⟨x,rfl⟩ := b.2 z
    obtain ⟨y,rfl⟩ := e.2 x
    exact ⟨_,compare_cross d y⟩

def flipXY (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] : C(X × Y,Y × X) :=
  ⟨Prod.swap,continuous_swap⟩

lemma pullH {T : Type u} [TopologicalSpace T] (f : C(X,Y)) (g : C(Y,T))
    (a : (Alg P T).Cohomology) :
    (pull P f).onCohomology ((pull P g).onCohomology a) =
      (pull P (g.comp f)).onCohomology a := by
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
  change classes (Alg P X) ((pull P f).onCycles ((pull P g).onCycles b)) =
    classes (Alg P X) ((pull P (g.comp f)).onCycles b)
  apply congrArg
  apply Subtype.ext
  change (pull P f).toAlgHom ((pull P g).toAlgHom b.val) =
    (spacePull P (TopCat.ofHom f ≫ TopCat.ofHom g)).toAlgHom b.val
  unfold pull spacePull
  rw [Functor.map_comp,P.composition]

include d in
/-- Pull back along the factor swap so that the base class remains on the
left, without commuting the two classes in the graded algebra. -/
lemma reverse_bijective (h : ProductsSpec.FiniteDegrees ℚ (TopCat.of X))
    (hs : (pull P (flipXY X Y)).IsQuasiIso) :
    Function.Bijective (cross (pull P (second X Y)).onCohomology
      (pull P (first X Y)).onCohomology) := by
  let s := (pull P (flipXY X Y)).onCohomology
  have eq : cross (pull P (second X Y)).onCohomology (pull P (first X Y)).onCohomology =
      s.toLinearMap.comp (forward P Y X) := by
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | add _ _ ha hb => rw [map_add,map_add,ha,hb]
    | tmul a b =>
      change (pull P (second X Y)).onCohomology a * (pull P (first X Y)).onCohomology b =
        s ((pull P (first Y X)).onCohomology a * (pull P (second Y X)).onCohomology b)
      unfold s
      rw [map_mul,pullH,pullH]
      rfl
  rw [eq]
  change Function.Bijective (s ∘ forward P Y X)
  exact Function.Bijective.comp (show Function.Bijective s from hs) (forward_bijective d h)

end JointTopology.Homotopy.HHirschDisk.Bridge

namespace JointTopology.Homotopy.HHirschDisk
open Bridge HUniversalPrimitive.Spec DeRham

theorem polynomialKunneth : PLKunneth.{u} := by
  intro S P X Y _ _ ι _ r j h gr bj
  obtain ⟨J,hJ⟩ := (comparisonTheorem P).1
  obtain ⟨G,_,_,hc,hn,_,_,_,_,ha⟩ := (comparisonTheorem P).2 J hJ
  let d : IntegrationData P := ⟨G,hc,hn,fun T => (ha T (Layers.absSub T)).1,
    fun T => (ha T (Layers.absSub T)).2⟩
  apply reverse_bijective d (finite_degrees d X (finite_cohomology (A := Alg P X) j h gr bj))
  exact homotopy_quasi P _ (flipXY Y X)
    (ContinuousMap.Homotopic.refl _) (ContinuousMap.Homotopic.refl _)

theorem diskComparison : Spec.diskComparison.{u} :=
  reduceToKunneth polynomialKunneth

end JointTopology.Homotopy.HHirschDisk
