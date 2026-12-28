import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HUniversal
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HHureOne
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HEM

noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits HomologicalComplex P202.Cellular P202Specs.Topology
open P202Specs.RelativeSingularChains P202Specs.RelativeFundamentalClass
open P202Specs.UniversalCoefficientsCohomology
namespace JointTopology.Homotopy.HUniversal
open Spec HDiskClass.Spec HPi.Spec Function
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {x : X} {y : Y} {A B : Type v} [AddCommGroup A] [AddCommGroup B] {r : ℕ}

lemma paths [CWStructure X] (M : Model A r X) : PathConnectedSpace X := by
  let := M.connected
  let := JointTopology.CWTopology.localPaths X
  exact PathConnectedSpace.of_locallyPathConnectedSpace

/-- Use the augmented sequence, including degree minus one of the point. -/
lemma redZero (x : X) [PathConnectedSpace X] : Subsingleton ((red x).homology 0) := by
  let P := boundaryPair X {x}
  let L := P202Specs.SingularChains.reducedFunctor.{0,0,u} ℤ ℤ
  let hs := shortExact_of_degreewise_shortExact (sequence L P)
    (P202.RelativeSingularChains.reduced_short_exact ℤ ℤ P)
  have : Nonempty P.sub := ⟨⟨x,rfl⟩⟩
  have h₁ := P202.SingularDegreeZero.nonemptyReducedMinusOne ℤ ℤ P.sub
  obtain ⟨e⟩ := P202.SingularDegreeZero.reducedDegreeZero ℤ ℤ (TopCat.of X)
  have : Subsingleton (ZerothHomotopy (TopCat.of X)) := by
    constructor
    intro a b
    obtain ⟨a,rfl⟩ := ZerothHomotopy.mk_surjective a
    obtain ⟨b,rfl⟩ := ZerothHomotopy.mk_surjective b
    exact Quotient.sound (PathConnectedSpace.joined (X := X) a b)
  have : Subsingleton (LinearMap.ker (P202Specs.SingularDegreeZero.componentSum ℤ ℤ (TopCat.of X))) :=
    P202.SingularDegreeZero.sumKernel_subsingleton ℤ ℤ (ZerothHomotopy (TopCat.of X))
  have : Subsingleton ((L.obj P.space).homology 0) := e.injective.subsingleton
  have hz : IsZero ((reduced ℤ ℤ P).homology 0) :=
    (hs.homology_exact₃ 0 (-1) (by decide)).isZero_X₂
      ((ModuleCat.isZero_of_subsingleton ((L.obj P.space).homology 0)).eq_of_src _ _)
      (h₁.eq_of_tgt _ _)
  obtain ⟨i⟩ := P202.RelativeSingularChains.relative_versions_iso ℤ ℤ P
  exact ModuleCat.subsingleton_of_isZero
    (((HomologicalComplex.homologyFunctor _ _ 0).mapIso i).isZero_iff.mp hz)

/-- In degree one the inclusion of the point splits on H₀, so the connecting map vanishes. -/
lemma projectBij (r : ℕ) (x : X) : Bijective (project r x) := by
  cases r with
  | succ n => exact ConcreteCategory.bijective_of_isIso (HDiskClass.proj n x)
  | zero =>
    let P := boundaryPair X {x}
    let hs := shortExact_of_degreewise_shortExact (sequence K P)
      (P202.RelativeSingularChains.ordinary_short_exact ℤ ℤ P)
    have : Subsingleton P.sub := ⟨fun a b => Subtype.ext
      ((show a.val = x from a.property).trans (show b.val = x from b.property).symm)⟩
    have hz := P202.SingularDegreeZero.totallyDisconnectedHomology ℤ ℤ P.sub
    have : Mono (project 0 x) :=
      (hs.homology_exact₂ 1).mono_g ((hz 1 (by decide)).eq_of_src _ _)
    let t : P.space ⟶ P.sub := TopCat.ofHom (ContinuousMap.const _ ⟨x,rfl⟩)
    have ht : P.inclusion ≫ t = 𝟙 P.sub := by
      apply TopCat.hom_ext
      apply ContinuousMap.ext
      intro a
      exact Subsingleton.elim _ _
    have : Mono (homologyMap (sequence K P).f 0) := by
      change Mono ((H 0).map P.inclusion)
      exact mono_of_mono_fac (show (H 0).map P.inclusion ≫ (H 0).map t = 𝟙 _ by
        rw [← Functor.map_comp, ht, (H 0).map_id])
    have : Epi (project 0 x) :=
      (hs.homology_exact₃ 1 0 (by decide)).epi_f (by
        apply (cancel_mono (homologyMap (sequence K P).f 0)).mp
        exact (hs.δ_comp 1 0 (by decide)).trans (zero_comp.symm))
    have : IsIso (project 0 x) := isIso_of_mono_of_epi _
    exact ConcreteCategory.bijective_of_isIso _

/-- The Ext term of the singular universal coefficient sequence vanishes. -/
lemma evalBij (A : Type v) [AddCommGroup A] (r : ℕ) (x : X)
    [Subsingleton ((red x).homology (r : ℤ))] :
    Bijective (evaluation ℤ A (red x) ((r+1 : ℕ) : ℤ)) := by
  obtain ⟨_,s⟩ := (P202.UniversalCoefficientsCohomology.singular_uct ℤ A).2
    (boundaryPair X {x})
  obtain ⟨α,_,_,he,hs,_⟩ := s r
  have : Module.Free ℤ ((red x).homology (r : ℤ)) := Module.Free.of_subsingleton ℤ _
  have : Subsingleton (actualExt ℤ A (red x) r) :=
    P103.Ch11.VanishingAndFlatness.ext_projective ℤ _ A Module.Projective.of_free
      (AlgebraicExt.resolutionFamily ℤ ((red x).homology r)).val
      (AlgebraicExt.resolutionFamily ℤ ((red x).homology r)).property 0
  refine ⟨?_,hs⟩
  intro a b h
  have hz := (he (a-b)).mp (by rw [map_sub,h,sub_self])
  obtain ⟨z,hz⟩ := hz
  exact sub_eq_zero.mp (hz.symm.trans ((congrArg α (Subsingleton.elim z 0)).trans (map_zero α)))

lemma projectNat (r : ℕ) (k : PointedMap X Y x y)
    (a : (H (r+1)).obj (TopCat.of X)) :
    project r y ((H (r+1)).map (TopCat.ofHom k.map) a) =
      homologyMap (chain k) ((r+1 : ℕ) : ℤ) (project r x a) := by
  let m : boundaryPair X {x} ⟶ boundaryPair Y {y} :=
    ⟨TopCat.ofHom k.map, by intro z hz; change z = x at hz; rw [hz]; exact k.point⟩
  have comm := congrArg (fun f => homologyMap f ((r+1 : ℕ) : ℤ)) (projection_map K m)
  simp only [homologyMap_comp] at comm
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom comm.symm) a

def first (h : Hure.{u}) [CWStructure X] (M : Model A r X) [PathConnectedSpace X] : Prop :=
  Subsingleton ((red M.point).homology (r : ℤ)) ∧ Bijective (h r X M.point) ∧
  ∀ a b, h r X M.point (a*b) = h r X M.point a + h r X M.point b

lemma abBij {G : Type u} [Group G] (e : G ≃* Multiplicative A) :
    Bijective (Abelianization.of : G → Abelianization G) := by
  constructor
  · intro a b he
    exact e.injective (congrArg (Abelianization.lift e.toMonoidHom) he)
  · rintro ⟨a⟩
    exact ⟨a,rfl⟩

/-- A natural choice in each degree, factoring through abelianization in degree one. -/
lemma comparison : ∃ h : Hure.{u}, normalized h ∧
    ∀ (A : Type v) [AddCommGroup A] (r : ℕ) (X : Type u) [TopologicalSpace X]
      [CWStructure X] [PathConnectedSpace X] (M : Model A r X), first h M := by
  obtain ⟨e,he,ne⟩ := HHureOne.hurewiczOne.{u}
  obtain ⟨z,g,f,hz,hg,_,_,_,hs,hf,_,ha,hn⟩ := C2_8.hurewicz.{u}
  let h : Hure.{u} := fun r X _ _ x => match r with
    | 0 => fun a => project 0 x
        (e (TopCat.of X) x (Additive.ofMul (Abelianization.of a)))
    | n+1 => fun a => project (n+1) x (f n X x a)
  refine ⟨h,⟨?_,?_,z,g,f,hz,hg,hs,hf,fun _ _ _ _ _ _ => rfl⟩,?_⟩
  · intro r X Y _ _ _ _ x y k a
    cases r with
    | zero =>
      exact (congrArg (project 0 y)
        (ne (TopCat.of X) (TopCat.of Y) x y k (Abelianization.of a))).trans (projectNat 0 k _)
    | succ n =>
      exact (congrArg (project (n+1) y) (hn n X Y x y k a)).trans (projectNat (n+1) k _)
  · intro X _ _ x a
    obtain ⟨hc,hc'⟩ := he (TopCat.of X) x a
    exact ⟨hc,congrArg (project 0 x) hc'⟩
  · intro A _ r X _ _ _ M
    cases r with
    | zero =>
      refine ⟨redZero M.point,?_,?_⟩
      · exact (projectBij 0 M.point).comp ((e (TopCat.of X) M.point).bijective.comp
          (Additive.ofMul.bijective.comp (abBij M.label)))
      · intro a b
        let E := e (TopCat.of X) M.point
        let p := project 0 M.point
        let t (a : positivePi 0 X M.point) := Additive.ofMul (Abelianization.of a)
        change p (E (t a + t b)) = p (E (t a)) + p (E (t b))
        rw [map_add,map_add]
    | succ n =>
      let := C1_6.cwGenerated X
      have low (j : ℕ) (hj : j+1 ≤ n+1) (y : X) : Subsingleton (positivePi j X y) := by
        obtain ⟨p⟩ := PathConnectedSpace.joined M.point y
        obtain ⟨E,_,_⟩ := (C1_3.existence.1 X M.point y p j).1
        have := M.vanishes j (by omega)
        exact E.surjective.subsingleton
      obtain ⟨bij,hv⟩ := ha n X M.point (fun y => PathConnectedSpace.joined y _) low
      refine ⟨hv (n+1) (by omega),(projectBij _ _).comp bij,?_⟩
      intro a b
      exact (congrArg (project (n+1) M.point) ((hs n X M.point).2.1 a b)).trans
        (map_add (project (n+1) M.point).hom _ _)

variable {h : Hure.{u}}

lemma uniqueClass [CWStructure X] [PathConnectedSpace X] (M : Model A r X)
    (hf : first h M) : ∃! c : cohom A r M.point, realizes h M c := by
  obtain ⟨hv,hb,hm⟩ := hf
  let e := Equiv.ofBijective _ hb
  let w (a : (red M.point).homology ((r+1 : ℕ) : ℤ)) := (M.label (e.symm a)).toAdd
  have hw (a) : w (h r X M.point a) = (M.label a).toAdd :=
    congrArg (fun z => (M.label z).toAdd) (e.symm_apply_apply a)
  have add (a b) : w (a+b) = w a + w b := by
    obtain ⟨a,rfl⟩ := hb.surjective a
    obtain ⟨b,rfl⟩ := hb.surjective b
    rw [← hm,hw,hw,hw,map_mul]
    rfl
  let l : (red M.point).homology ((r+1 : ℕ) : ℤ) →ₗ[ℤ] A :=
    { toFun := w, map_add' := add, map_smul' := by
        intro n a
        exact (congrArg w (int_smul_eq_zsmul _ n a)).trans (map_zsmul (AddMonoidHom.mk' w add) n a) }
  have ev := evalBij A r M.point
  obtain ⟨c,hc⟩ := ev.surjective l
  refine ⟨c,?_,?_⟩
  · intro _ a
    rw [hc]
    exact hw a
  · intro d hd
    apply ev.injective
    rw [hc]
    apply LinearMap.ext
    intro z
    obtain ⟨a,rfl⟩ := hb.surjective z
    exact (hd a).trans (hw a).symm

lemma coeffEval (x : X) (l : A →ₗ[ℤ] B) (c : cohom A r x)
    (z : (red x).homology ((r+1 : ℕ) : ℤ)) :
    evaluation ℤ B (red x) _ (homologyMap (coefficientMap ℤ A B (red x) l)
      ((r+1 : ℕ) : ℤ) c) z = l (evaluation ℤ A (red x) _ c z) := by
  have he := P202.UniversalCoefficientsCohomology.evaluation_natural ℤ A B
    (𝟙 (red x)) l ((r+1 : ℕ) : ℤ) c z
  unfold dualMap at he
  rw [CategoryTheory.op_id, CategoryTheory.Functor.map_id, Category.id_comp, homologyMap_id] at he
  exact he

lemma naturalClass [CWStructure X] [CWStructure Y] [PathConnectedSpace X]
    [PathConnectedSpace Y] (hn : normalized h) (M : Model A r X) (N : Model B r Y)
    (hf : first h M) (k : PointedMap X Y M.point N.point) (l : A →ₗ[ℤ] B)
    (c : cohom A r M.point) (d : cohom B r N.point)
    (hc : realizes h M c) (hd : realizes h N d)
    (hl : ∀ a, (N.label (induced r k a)).toAdd = l (M.label a).toAdd) :
    pullChange r k (LinearMap.id : B →ₗ[ℤ] B) d =
      homologyMap (coefficientMap ℤ A B (red M.point) l) ((r+1 : ℕ) : ℤ) c := by
  have := hf.1
  apply (evalBij B r M.point).injective
  apply LinearMap.ext
  intro z
  obtain ⟨a,rfl⟩ := hf.2.1.surjective z
  refine (P202.UniversalCoefficientsCohomology.evaluation_natural ℤ B B
    (chain k) LinearMap.id ((r+1 : ℕ) : ℤ) d _).trans ?_
  rw [← hn.1 r X Y M.point N.point k a, hd, LinearMap.id_apply, hl, coeffEval, hc]

theorem universal : Spec.universal.{u,v} := by
  obtain ⟨h,hn,hf⟩ := comparison.{u,v}
  refine ⟨h,hn,?_,?_,?_⟩
  · intro A _ r X _ _ M
    have := paths M
    exact ⟨paths M,uniqueClass M (hf A r X M)⟩
  · intro A B _ _ r X Y _ _ x y k l c z
    exact P202.UniversalCoefficientsCohomology.evaluation_natural ℤ A B
      (chain k) l ((r+1 : ℕ) : ℤ) c z
  · intro A B _ _ r X Y _ _ _ _ M N
    have := paths M
    have := paths N
    exact naturalClass hn M N (hf A r X M)

end JointTopology.Homotopy.HUniversal
