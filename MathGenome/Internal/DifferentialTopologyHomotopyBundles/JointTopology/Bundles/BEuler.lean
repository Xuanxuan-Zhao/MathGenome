import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BEuler
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BThomClass
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.LocalCompare

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 300000
open CategoryTheory P202Specs.RelativeSingularChains
open Top03Specs.LocalSingular (vertex simplexArrow)
open P202Specs.SingularChains (face)
namespace JointTopology.Euler
open BOrientationSpec BundleOrientationSpec ThomSpec ThomClassSpec LocalSystems EulerSpec
universe u w
attribute [-instance] AddCommGroup.toIntModule
abbrev integralEuler : EulerSpec.integralEulerType.{w} := @EulerSpec.integralEuler.{w}
abbrev euler : EulerSpec.eulerType.{u,w} := @EulerSpec.euler.{u,w}
abbrev orientedEuler : EulerSpec.orientedEulerType.{u,w} := @EulerSpec.orientedEuler.{u,w}
abbrev zeroEuler : EulerSpec.zeroEulerType.{w} := @EulerSpec.zeroEuler.{w}
abbrev signedEuler : EulerSpec.signedEulerType.{u,w} := @EulerSpec.signedEuler.{u,w}

section Descent
variable {R : Type u} [CommRing R] {P Q : Pair.{w}}
  {A : System.{0,0,w} ℤ P.space} {B : System.{u,u,w} R Q.space}
  (F : ∀ n, RelativeCochain P A n →+ RelativeCochain Q B n)
  (hF : ∀ n a, relativeCoboundary Q B n (F n a) = F (n+1) (relativeCoboundary P A n a))

include hF in
lemma descend (n : ℕ) (c : localH ℤ P A n) :
    ∃! d : localH R Q B n, ∀ a : cycles ℤ P A n, Submodule.Quotient.mk a = c →
      ∃ b : cycles R Q B n, Submodule.Quotient.mk b = d ∧ b.val = F n a.val := by
  let G : cycles ℤ P A n → cycles R Q B n := fun a =>
    ⟨F n a.val, LinearMap.mem_ker.mpr (by rw [hF, LinearMap.mem_ker.mp a.property,map_zero])⟩
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ c
  refine ⟨Submodule.Quotient.mk (G z), ?_, ?_⟩
  · intro a ha
    refine ⟨G a,(Submodule.Quotient.eq _).mpr ?_,rfl⟩
    have h := (Submodule.Quotient.eq _).mp ha
    change a.val - z.val ∈ boundaries ℤ P A n at h
    change F n a.val - F n z.val ∈ boundaries R Q B n
    rw [← map_sub]
    cases n with
    | zero =>
      change a.val - z.val = 0 at h
      rw [h,map_zero]
      exact Submodule.zero_mem _
    | succ k =>
      obtain ⟨b,hb⟩ := h
      exact ⟨F k b,(hF k b).trans (congrArg (F (k+1)) hb)⟩
  · intro d hd
    obtain ⟨b,rfl,hb⟩ := hd z rfl
    exact congrArg Submodule.Quotient.mk (show b = G z from Subtype.ext hb)

end Descent

variable {X : Type w} [TopologicalSpace X] {R : Type u} [CommRing R]
  {L : System.{0,0,w} ℤ X} {K : System.{u,u,w} R X}
  (f : ∀ x, L.obj x →+ K.obj x)
  (hf : ∀ x y (p : x ⟶ y) z, f y (L.map p z) = K.map p (f x z))

def onCochains (n : ℕ) :
    RelativeCochain (base X) L n →+ RelativeCochain (base X) K n where
  toFun a := ⟨fun s => f ⟨vertex s 0⟩ (a.val s), fun _ h =>
    (h (Top03Specs.LocalSingular.initial _)).elim⟩
  map_zero' := Subtype.ext (funext (fun _ => map_zero _))
  map_add' _ _ := Subtype.ext (funext (fun _ => map_add _ _ _))

include hf in
lemma onCochains_comm (n : ℕ) (a : RelativeCochain (base X) L n) :
    relativeCoboundary (base X) K n (onCochains f n a) =
      onCochains f (n+1) (relativeCoboundary (base X) L n a) := by
  apply Subtype.ext
  funext s
  change coboundary K n (onCochains f n a).val s =
    f ⟨vertex s 0⟩ (coboundary L n a.val s)
  rw [Compare.coboundary_eval,Compare.coboundary_eval,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  apply congrArg (fun v : Fiber K s => (-1 : ℤ)^i.val • v)
  apply (faceTransport K i s).injective
  rw [LinearEquiv.apply_symm_apply]
  have h : ∀ z : Fiber L s, f ⟨vertex (face i s) 0⟩ (faceTransport L i s z) =
      faceTransport K i s (f ⟨vertex s 0⟩ z) :=
    hf _ _ (simplexArrow (SimplexCategory.δ i).op s)
  rw [← h,LinearEquiv.apply_symm_apply]
  rfl

include hf in
lemma exists_image {n : ℕ} (c : localH ℤ (base X) L n) :
    ∃ d, represents R (K := K) f c d := by
  obtain ⟨d,hd,_⟩ := descend (onCochains f) (onCochains_comm f hf) n c
  refine ⟨d,fun a ha => ?_⟩
  obtain ⟨b,hb,e⟩ := hd a ha
  exact ⟨b,hb,fun s => congrArg (fun z : RelativeCochain (base X) K n => z.val s) e⟩

lemma converted (R : Type u) [CommRing R] (t : constLine ℤ X ≅ L)
    {n : ℕ} (c : localH ℤ (base X) L n) :
    ∃ d, represents R (K := constLine R X) (convert R t) c d := by
  apply exists_image
  intro x y p z
  exact congrArg (Int.castRingHom R) (congrArg
    (fun g : L.obj x ⟶ (constLine ℤ X).obj y => g z) (t.inv.naturality p))

theorem images : imagesType.{u,w} := by
  intro X _ V O R _ hr
  constructor
  · apply Classical.epsilon_spec
    apply exists_image
    intro x y p z
    rfl
  · intro t
    exact Classical.epsilon_spec (converted R t _)

lemma inv_generator (t : constLine ℤ X ≅ constLine ℤ X) (x : FundamentalGroupoid X) :
    t.inv.app x (1 : ℤ) = t.hom.app x (1 : ℤ) := by
  let e : ℤ ≃ₗ[ℤ] ℤ := (t.app x).toLinearEquiv
  have h : e 1 * e.symm 1 = 1 := by
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one, e.apply_symm_apply]
  change e.symm 1 = e 1
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h with he|he <;>
    rw [he] at h ⊢ <;> simp only [one_mul,neg_one_mul] at h <;> omega

lemma unit_exists (X : Type w) [TopologicalSpace X] : ∃ c, unitTest (X := X) c := by
  let L := constLine ℤ X
  let a : RelativeCochain (base X) L 0 :=
    ⟨fun _ => (1 : ℤ),fun _ h => (h (Top03Specs.LocalSingular.initial _)).elim⟩
  have h : a ∈ cycles ℤ (base X) L 0 := by
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    funext s
    change coboundary L 0 a.val s = 0
    rw [Compare.coboundary_eval,Fin.sum_univ_two]
    change (1 : ℤ) • (1 : ℤ) + (-1 : ℤ) • (1 : ℤ) = 0
    norm_num
  exact ⟨_,⟨a,h⟩,rfl,fun _ => rfl⟩

theorem zero : EulerSpec.zeroType.{u,w} := by
  intro X _ V hr R _
  have hu : unitTest (zeroEuler V hr) := Classical.epsilon_spec (unit_exists X)
  refine ⟨hu, fun t => ?_⟩
  have ht : represents R (K := constLine R X) (convert R t) (zeroEuler V hr)
      (signedEuler V R hr t) := Classical.epsilon_spec (converted R t _)
  obtain ⟨a,ha,h⟩ := hu
  obtain ⟨b,hb,h'⟩ := ht a ha
  refine ⟨ht,b,hb,fun s => ?_⟩
  rw [h' s,h s,← inv_generator]
  rfl

section Restrict
variable (V : VBundle ℝ X) (O : Orientation V)

lemma comm_pull {P Q : Pair.{w}} (A : System.{0,0,w} ℤ P.space)
    (B : System.{0,0,w} ℤ Q.space) (i : P ⟶ Q) (t : pullback i.map B ⟶ A)
    (n : ℕ) (a : RelativeCochain Q B n) :
    relativeCoboundary P A n ((relativePull i (K := B) (L := A) t n).toAddMonoidHom a) =
      (relativePull i (K := B) (L := A) t (n+1)).toAddMonoidHom (relativeCoboundary Q B n a) :=
  (((Compare.pairs P A n).2 (B := B) i).2 t).1 a

def sectionPull (n : ℕ) :
    RelativeCochain (absolutePair (punctured V)) (coeff V O) n →+
      RelativeCochain (base X) O.system n :=
  (relativePull (Q := absolutePair (punctured V)) (sectionMap V) (K := coeff V O) (L := O.system)
    (by exact sectionCoeff V O) n).toAddMonoidHom

lemma section_comm (n : ℕ) (a : RelativeCochain (absolutePair (punctured V)) (coeff V O) n) :
    relativeCoboundary (base X) O.system n (sectionPull V O n a) =
      sectionPull V O (n+1) (relativeCoboundary (absolutePair (punctured V)) (coeff V O) n a) := by
  unfold sectionPull
  exact comm_pull (P := base X) (Q := absolutePair (punctured V)) O.system (coeff V O) (sectionMap V) (sectionCoeff V O) n a

lemma restriction_unique (hr : 0 < V.rank) : ∃! c, EulerSpec.restriction V O c := by
  let U := ThomClass.thomClass V O hr
  let c := forgetLocal ℤ (punctured V) (coeff V O) V.rank U
  obtain ⟨d,hd,hu⟩ := descend (sectionPull V O) (section_comm V O) V.rank c
  refine ⟨d, ?_, ?_⟩
  · intro e he u h a ha
    have eq : u = U := (ThomClass.unique V O hr e he).unique h
      (ThomClass.normalized_thomClass V O hr e he)
    subst u
    obtain ⟨b,hb,hb'⟩ := hd a ha
    refine ⟨b,hb,fun s => ?_⟩
    rw [hb']
    rfl
  · intro d' hd'
    apply hu
    intro a ha
    have he : ∀ x, LiftCompatible V x (ThomClass.canonicalLift V x) :=
      fun x => (BundleOrientation.bridge V x).1.choose_spec
    obtain ⟨b,hb,hb'⟩ := hd' _ he U (ThomClass.normalized_thomClass V O hr _ he) a ha
    exact ⟨b,hb,Subtype.ext (funext hb')⟩

end Restrict

theorem restriction : restrictionType.{w} := by
  intro X _ V O hr
  have h := restriction_unique V O hr
  exact ⟨Classical.epsilon_spec h.exists,h⟩

/-- On the rank-zero pair, forgetting support leaves the constant Thom
cocycle unchanged. Restricting it gives the canonical Euler unit. -/
lemma zero_restriction (V : VBundle ℝ X) (hr : V.rank = 0) :
    ∃ (a : cycles ℤ (punctured V) (constLine ℤ (punctured V).space) 0)
      (b : cycles ℤ (base X) (constLine ℤ X) 0),
      (∀ s, a.val.val s = (1 : ℤ)) ∧ Submodule.Quotient.mk b = zeroEuler V hr ∧
      ∀ s, b.val.val s = a.val.val (Top03Specs.LocalSingular.postcompose (sectionMap V).map s) := by
  obtain ⟨_,⟨a,_,ha⟩,_⟩ := (ThomClass.zero V hr).2
  obtain ⟨b,hb,h⟩ := (zero V hr ℤ).1
  exact ⟨a,b,ha,hb,fun s => (h s).trans (ha _).symm⟩
end JointTopology.Euler
