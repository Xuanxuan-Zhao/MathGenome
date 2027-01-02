import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Symmetric
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Assembly
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.PermutationModels

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs JointGeometry.CWReplacement.Specs
namespace IndexGeometry.TOP05.Symmetric
open OrthogonalSpec ConvolutionSpec ConfigurationSpec PermutationSpec SymmetricSpec
open PermutationRestriction

theorem realization : realizesLevels Realize.R := by
  refine ⟨fun X n => Homeomorph.refl _, by intros; rfl, ?_, ?_⟩
  · exact fun X n _ x t s => Realize.structure_eval X n x t s
  · exact fun _ _ f n _ x t => Realize.level_chart f n x t

/-- Two stable maps to omega objects become isomorphic under the source
already in the level localization. Thus any invariant of level equivalence
computes the same comparison for both replacements. -/
theorem transfer {X Y Z : Sim} (f : X ⟶ Y) (g : X ⟶ Z)
    (hy : omega Y) (hz : omega Z) (hf : stable f) (hg : stable g)
    (j : ℤ) (h : IsIso ((Realize.groups j).map f)) :
    IsIso ((Realize.groups j).map g) := by
  let L := levelWeak.{0}.Q
  obtain ⟨a,ha⟩ := (hf Z hz).2 (L.map g)
  obtain ⟨b,hb⟩ := (hg Y hy).2 (L.map f)
  change L.map f ≫ a = L.map g at ha
  change L.map g ≫ b = L.map f at hb
  have : IsIso a := by
    refine ⟨⟨b,?_,?_⟩⟩
    · apply (hf Y hy).1
      change L.map f ≫ a ≫ b = L.map f ≫ 𝟙 _
      rw [← Category.assoc, ha, hb, Category.comp_id]
    · apply (hg Z hz).1
      change L.map g ≫ b ≫ a = L.map g ≫ 𝟙 _
      rw [← Category.assoc, hb, ha, Category.comp_id]
  let G := Localization.lift _ (Realize.groupsWeak.{0} j) L
  let e : L ⋙ G ≅ Realize.groups j := Localization.fac _ (Realize.groupsWeak j) L
  have : IsIso (G.map (L.map f)) := (NatIso.isIso_map_iff e f).mpr h
  apply (NatIso.isIso_map_iff e g).mp
  change IsIso (G.map (L.map g))
  rw [← ha, G.map_comp]
  infer_instance

open IndexGeometry.TOP05.Convolution
private lemma jl {a b} (x : V a) (y : V b) (i : Fin a) :
    joinV x y (Fin.castAdd b i) = x i := by
  change (split a b (joinV x y)).ofLp.1 i = x i
  simp [joinV]

private lemma jr {a b} (x : V a) (y : V b) (i : Fin b) :
    joinV x y (Fin.natAdd a i) = y i := by
  change (split a b (joinV x y)).ofLp.2 i = y i
  simp [joinV]

private lemma sendsPerm {a b} (e : Fin a ≃ Fin b) (x : V a) (y : V b)
    (h : ∀ i, x i = y (e i)) : sends (permutation e) x y := by
  refine ⟨_,rfl,?_⟩
  change 0 + LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e x = y
  rw [zero_add]
  ext i
  change x (e.symm i) = y i
  rw [h, e.apply_symm_apply]

lemma swap_eq (a b) : permutation (swapBlocks a b) = sw b a := by
  apply jext
  intro v
  obtain ⟨x,y,rfl⟩ := decomp v
  refine ⟨_,?_,sSw x y⟩
  apply sendsPerm
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [jl, show swapBlocks a b (Fin.castAdd a j) = Fin.natAdd a j by
      simp [swapBlocks], jr]
  · rw [jr, show swapBlocks a b (Fin.natAdd b j) = Fin.castAdd b j by
      simp [swapBlocks], jl]

lemma assoc_eq (a b c) : permutation (finCongr (Nat.add_assoc a b c).symm) = re a b c := by
  apply jext
  intro v
  obtain ⟨x,w,rfl⟩ := decomp v
  obtain ⟨y,z,rfl⟩ := decomp w
  refine ⟨_,?_,sRe x y z⟩
  apply sendsPerm
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [jl, show finCongr (Nat.add_assoc a b c).symm (Fin.castAdd (b+c) j) =
      Fin.castAdd c (Fin.castAdd b j) from Fin.ext rfl, jl, jl]
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · rw [jr, jl, show finCongr (Nat.add_assoc a b c).symm (Fin.natAdd a (Fin.castAdd c k)) =
        Fin.castAdd c (Fin.natAdd a k) from Fin.ext rfl, jl, jr]
    · rw [jr, jr, show finCongr (Nat.add_assoc a b c).symm (Fin.natAdd a (Fin.natAdd b k)) =
        Fin.natAdd (a+b) k by ext; simp [Nat.add_assoc], jr]

theorem positiveSingular (A : Sp.{0}) (kan : ∀ n, SSet.KanComplex ((singular A).level n).obj)
    (h : ∀ n, 0 < n → JointTopology.Homotopy.HPi.Spec.weakEquivalence
      (adjoint ((restrict A).obj.structureMap n)).hom) : positive (singular A) := by
  refine ⟨kan, fun n hn => ?_⟩
  let f := TopCat.ofHom (adjoint ((restrict A).obj.structureMap n)).hom
  refine ⟨sing (loops (A.val.level (n+1))), loopEquiv _, TopCat.toSSet.map f,
    (singularWeak f).mpr (h n hn), ?_, ?_⟩
  · intro p q l x r g s
    apply (TopCat.toSSetObjEquiv (TopCat.of (A.val.level (n+1))) r).injective
    ext t
    change asPath (ev (A := loops (A.val.level (n+1))) x ((t.map g.unop).map l.unop))
      (time s t) = _
    rw [Convexity.StdSimplex.map_map]
    rfl
  · intro p x q l s
    rfl

theorem semistable (hc : PermutationSpec.comparison.{0}) (A : Sp.{0}) :
    (∃ (Z : Sim) (i : U.obj A ⟶ Z), omega Z ∧ stable i) ∧
    ∀ (Z : Sim) (i : U.obj A ⟶ Z), omega Z → stable i →
      ∀ j, IsIso ((Realize.groups j).map i) := by
  obtain ⟨Q,u,h⟩ := StableTests.replacement.{0}
  have ho := singularOmega hc.1 (Q.obj A) (h A).1
  have hs := (hc.2.1 (u.app A)).mp (h A).2
  exact ⟨⟨_,_,ho,hs⟩, fun _ i hz hi j =>
    transfer _ i ho hz hs hi j ((Realize.groupsSingular (u.app A) j).mpr ((h A).2 j))⟩

/-- Compute the product by the Day universal property on the prolongation
of the cofibrant smash, then check the strict formula on every simplex. -/
theorem products (hc : PermutationSpec.comparison.{0}) (hl : PermutationSpec.loc.{0})
    (A : Sp.{0}) (r : OrthRing A) (s : SymRing (U.obj A))
    (hs : ∀ q a k x y t, ev (A := A.val.level (a+k)) (s.pair q a k x y) t =
      r.pair a k (ev (A := A.val.level a) x t) (ev (A := A.val.level k) y t))
    (Z : Sim) (i : U.obj A ⟶ Z) : multiplicative Realize.R A r s Z i := by
  obtain ⟨_,creates,P,adj,Q,q,_,rep,unit,_,_,sm⟩ := hc
  let C := Q.obj (U.obj A)
  let c : C ⟶ U.obj A := q.app (U.obj A)
  obtain ⟨hC,ht,hw⟩ := rep (U.obj A)
  obtain ⟨T,p,hp,hT,d,hd⟩ := sm.2 C C hC hC
  let f : P.obj C ⟶ A := (adj.homEquiv C A).symm c
  have ef : adj.unit.app C ≫ U.map f = c := by
    have e : adj.homEquiv C A f = c := (adj.homEquiv C A).apply_symm_apply c
    rwa [Adjunction.homEquiv_apply] at e
  have wf : W f := by
    apply (creates f).mpr
    intro B hB
    have hcomp := hl.2 c hw B hB
    rw [← ef, Functor.map_comp] at hcomp
    simp only [Category.assoc] at hcomp
    exact ((unit C hC).2 B hB).of_comp_iff' _ |>.mp hcomp
  let v := Convolution.pre r.toPairing (show Map _ _ from f) (show Map _ _ from f)
  let b : P.obj T ⟶ A := liftPair d v
  let m := adj.unit.app T ≫ U.map b
  refine ⟨P,adj,C,c,T,p,m,d,b,hC,ht,hw,hp,hT,(unit T hT).2,(unit C hC).2,
    (unit C hC).1,wf,?_,hd,liftP d v,?_⟩
  · intro l a k x y
    apply (TopCat.toSSetObjEquiv (TopCat.of (A.val.level (a+k))) l).injective
    ext t
    change (liftPair d v).level (a+k)
      (ev (A := (P.obj T).val.level (a+k))
        (((show Hom _ _ from adj.unit.app T).app (a+k)).app l (p.pair l a k x y)) t) =
      ev (A := A.val.level (a+k)) (s.pair l a k (app c a l x) (app c k l y)) t
    rw [hd, liftP, hs, ← ef]
    rfl
  · intro j
    simp only [m, Functor.map_comp, Category.assoc]

/-- The trivial fibration has based sections separately at every level.
No equivariance or spectrum section is needed for sphere representatives. -/
theorem levelSection {C X : Sim} (c : C ⟶ X) (hc : PermutationSpec.trivial c) (a : ℕ) :
    ∃ l : (X.level a).obj ⟶ (C.level a).obj,
      (∀ q, l.app q ((X.level a).pt q) = (C.level a).pt q) ∧
      ∀ q x, app c a q (l.app q x) = x := by
  let S : (X.level a).obj.Subcomplex :=
    { obj := fun q => {(X.level a).pt q}
      map := by
        intro q r f x hx
        change x = _ at hx
        subst x
        exact (X.level a).nat f }
  let t : (S : SSet) ⟶ (C.level a).obj :=
    { app := fun q => ↾fun _ => (C.level a).pt q
      naturality := by
        intro q r f
        apply ConcreteCategory.hom_ext
        intro x
        exact ((C.level a).nat f).symm }
  let p : Hom C X := c
  have sq : CommSq t S.ι (p.app a) (𝟙 _) := by
    constructor
    apply NatTrans.ext
    funext q
    apply ConcreteCategory.hom_ext
    intro x
    exact (p.pt a q).trans (show x.val = (X.level a).pt q from x.property).symm
  have := PermutationSmash.allMono (p := p) hc a S
  exact ⟨sq.lift,fun q => ConcreteCategory.congr_hom
    (congrArg (fun f => NatTrans.app f q) sq.fac_left) ⟨_,rfl⟩,
    fun q x => ConcreteCategory.congr_hom
      (congrArg (fun f => NatTrans.app f q) sq.fac_right) x⟩

/-- After lifting each input independently, the derived product followed
by comparison to Z agrees simplex by simplex with multiplying first.
This works on whole levels, hence also after precomposition with any
pair of based simplicial spheres and the same ordering of coordinates. -/
theorem onRepresentatives {C X T Z : Sim} (c : C ⟶ X) (hc : PermutationSpec.trivial c)
    (p : ProductMap C C T) (s : SymRing X) (m : T ⟶ X) (i : X ⟶ Z)
    (hm : ∀ q a b x y, app m (a+b) q (p.pair q a b x y) =
      s.pair q a b (app c a q x) (app c b q y)) :
    ∃ l : ∀ a, (X.level a).obj ⟶ (C.level a).obj,
      (∀ a q, (l a).app q ((X.level a).pt q) = (C.level a).pt q) ∧
      (∀ a q x, app c a q ((l a).app q x) = x) ∧
      ∀ q a b x y, app (m ≫ i) (a+b) q (p.pair q a b ((l a).app q x) ((l b).app q y)) =
        app i (a+b) q (s.pair q a b x y) := by
  choose l hl hr using levelSection c hc
  refine ⟨l,hl,hr,?_⟩
  intro q a b x y
  apply congrArg (app i (a+b) q)
  change app m (a+b) q (p.pair q a b _ _) = _
  rw [hm,hr,hr]

open CategoryTheory.Limits JointGeometry.StableModels
open private stageStep_isIso_of_omega piMap_bijective_of_weakEquivalence from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels

/-- In the stable diagram the index n refers to level tailStart j + n.
From n = 1 onward each step is an isomorphism, including in negative
degrees. The forward shift discards the exceptional strict zero level. -/
theorem tailStep (A : Sp.{0}) (h : IsOmegaSpectrum (forwardShift (restrict A).obj))
    (j : ℤ) (n : ℕ) :
    IsIso ((stablePiDiagram (Realize.R.obj (U.obj A)).obj j).map
      (homOfLE (Nat.le_succ (n+1)))) := by
  let f := stablePiNatTrans (Realize.counit A).hom j
  have iso (k : ℕ) : IsIso (f.app k) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    exact piMap_bijective_of_weakEquivalence (Realize.counitLevel (A.val.level (tailStart j+k)))
      (Cellular.singularCounit.1 _).2 (excessDegree j+k)
  rw [← isIso_comp_right_iff _ (f.app (n+1+1)), f.naturality,
      isIso_comp_left_iff]
  simp only [stablePiDiagram, Functor.ofSequence_map_homOfLE_succ]
  exact stageStep_isIso_of_omega _ h (tailStart j+n) (excessDegree j+(n+1))

theorem highEvaluation (A : Sp.{0}) (h : IsOmegaSpectrum (forwardShift (restrict A).obj))
    (j : ℤ) (k : ℕ) :
    Function.Surjective (colimit.ι (stablePiDiagram (Realize.R.obj (U.obj A)).obj j) (k+1)) := by
  let B := stablePiDiagram (Realize.R.obj (U.obj A)).obj j
  intro x
  obtain ⟨m,y,rfl⟩ := Concrete.colimit_exists_rep B x
  by_cases hm : m ≤ k+1
  · refine ⟨B.map (homOfLE hm) y,?_⟩
    erw [← ConcreteCategory.comp_apply, colimit.w]
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hm)
  clear hm
  induction d with
  | zero => exact ⟨y,rfl⟩
  | succ d ih =>
    let n := k+1+d
    have iso : IsIso (B.map (homOfLE (Nat.le_succ n))) := by
      exact Eq.mpr (congrArg (fun l => IsIso (B.map (homOfLE (Nat.le_succ l))))
        (Nat.add_right_comm k 1 d)) (tailStep A h j (k+d))
    obtain ⟨z,rfl⟩ := ((ConcreteCategory.isIso_iff_bijective _).mp iso).2 y
    erw [← ConcreteCategory.comp_apply, colimit.w]
    exact ih z

theorem kuHighEvaluation (j : ℤ) (k : ℕ) :
    Function.Surjective (colimit.ι
      (stablePiDiagram (Realize.R.obj (U.obj Configuration.ku)).obj j) (k+1)) :=
  highEvaluation Configuration.ku (fun n => Assembly.ku_positive (n+1) (Nat.succ_pos n)) j k

def kuRing : OrthRing Configuration.ku where
  toPairing := Configuration.multiplication
  one := eta (OnePoint.some 0)
  rightUnit := fun _ => Configuration.right_unit
  assoc := by
    intro a b c x y z
    rw [assoc_eq]
    exact Configuration.mul_assoc_law x y z
  comm := by
    intro a b x y
    rw [swap_eq]
    exact Configuration.mul_swap x y

theorem comparison : SymmetricSpec.result := by
  let A := Configuration.ku
  let s := PermutationModels.restrictRing kuRing
  have hs : ∀ q a k x y t, ev (A := A.val.level (a+k)) (s.pair q a k x y) t =
      kuRing.pair a k (ev (A := A.val.level a) x t) (ev (A := A.val.level k) y t) :=
    by intros; rfl
  obtain ⟨ex,iso⟩ := semistable PermutationModels.comparison A
  refine ⟨Configuration.act,Configuration.valid,fun _ _ => Configuration.act_formula,
    kuRing,s,rfl,fun _ _ => Configuration.mul_formula,by intros; rfl,hs,
    positiveSingular A (PermutationModels.singularKan A) Assembly.ku_positive,
    Realize.R,realization,ex,?_⟩
  intro Z i hz hi
  exact ⟨iso Z i hz hi, products PermutationModels.comparison PermutationModels.loc A kuRing s hs Z i⟩

end IndexGeometry.TOP05.Symmetric
