import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Devissage.QuillenDevissage
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Devissage.LayerContraction
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.QuillenKSpace
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.QuillenA

open CategoryTheory CategoryTheory.Limits
open scoped Topology unitInterval ContinuousMap

universe u v w

noncomputable section

namespace KTheoryFoundations.Devissage

open TopologyModelSpec
open ContinuousMap (Homotopic)
open P202Specs.Topology (HasHomotopyInverse)

section LoopSpaces

variable {X : Type u} {Y : Type v} {Z : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

private def loopsAtImage (f : C(X, Y)) (x : X) : C(Path x x, Path (f x) (f x)) :=
  (loopMap (⟨f, rfl⟩ : BasedMap x (f x))).map

private theorem loopsAtImage_comp (f : C(X, Y)) (g : C(Y, Z)) (x : X) :
    loopsAtImage (g.comp f) x = (loopsAtImage g (f x)).comp (loopsAtImage f x) := by
  ext p t
  rfl

private theorem loopsAtImage_id (x : X) :
    loopsAtImage (ContinuousMap.id X) x = ContinuousMap.id _ := by
  ext p t
  rfl

private def prepend {a b c : X} (p : Path a b) : C(Path b c, Path a c) :=
  ⟨p.trans, continuous_const.path_trans continuous_id⟩

private def append {a b c : X} (p : Path b c) : C(Path a b, Path a c) :=
  ⟨(·.trans p), continuous_id.path_trans continuous_const⟩

/-- The standard path reparametrization homotopy varies continuously with the path. -/
private theorem continuous_reparamHomotopy {D : Type*} [TopologicalSpace D] {a b : X}
    {p : D → Path a b} (hp : Continuous p) {φ : I → I} (hφ : Continuous φ)
    (h₀ : φ 0 = 0) (h₁ : φ 1 = 1) :
    Continuous (fun z : D × (I × I) => (Path.Homotopy.reparam (p z.1) φ hφ h₀ h₁) z.2) := by
  let unitPath : Path (0 : I) 1 := ⟨ContinuousMap.id _, rfl, rfl⟩
  let h := Path.Homotopy.reparam unitPath φ hφ h₀ h₁
  exact (Path.continuous_uncurry_iff.mpr hp).comp
    (continuous_fst.prodMk (h.continuous.comp continuous_snd))

private theorem continuous_transReflReparam {D : Type*} [TopologicalSpace D] {a b : X}
    {p : D → Path a b} (hp : Continuous p) :
    Continuous (fun z : D × (I × I) =>
      (Path.Homotopy.reparam (p z.1)
        (fun t => ⟨Path.Homotopy.transReflReparamAux t, Path.Homotopy.transReflReparamAux_mem_I t⟩)
        (by fun_prop) (Subtype.ext Path.Homotopy.transReflReparamAux_zero)
        (Subtype.ext Path.Homotopy.transReflReparamAux_one)) z.2) :=
  continuous_reparamHomotopy hp _ _ _

private theorem continuous_transAssocReparam {D : Type*} [TopologicalSpace D] {a b : X}
    {p : D → Path a b} (hp : Continuous p) :
    Continuous (fun z : D × (I × I) =>
      (Path.Homotopy.reparam (p z.1)
        (fun t => ⟨Path.Homotopy.transAssocReparamAux t, Path.Homotopy.transAssocReparamAux_mem_I t⟩)
        (by fun_prop) (Subtype.ext Path.Homotopy.transAssocReparamAux_zero)
        (Subtype.ext Path.Homotopy.transAssocReparamAux_one)) z.2) :=
  continuous_reparamHomotopy hp _ _ _

private theorem prepend_refl {a b : X} :
    (prepend (c := b) (Path.refl a)).Homotopic (ContinuousMap.id _) := by
  refine ⟨{ toFun := fun (s, p) => (Path.Homotopy.reflTrans p).eval s
            continuous_toFun := Path.continuous_uncurry_iff.mp ?_
            map_zero_left := fun p => Path.Homotopy.eval_zero _
            map_one_left := fun p => Path.Homotopy.eval_one _ }⟩
  change Continuous (fun p : (I × Path a b) × I =>
    (Path.Homotopy.reflTrans p.1.2) (p.1.1, p.2))
  simp only [Path.Homotopy.reflTrans, Path.Homotopy.cast_apply,
    Path.Homotopy.symm₂_apply, Path.Homotopy.transRefl, Path.Homotopy.symm_apply]
  exact (continuous_transReflReparam (Path.continuous_symm (x := a) (y := b))).comp
    (f := fun z : (I × Path a b) × I => (z.1.2, (σ z.1.1, σ z.2))) (by fun_prop)

private theorem append_refl {a b : X} :
    (append (a := a) (Path.refl b)).Homotopic (ContinuousMap.id _) := by
  refine ⟨{ toFun := fun (s, p) => (Path.Homotopy.transRefl p).eval s
            continuous_toFun := Path.continuous_uncurry_iff.mp ?_
            map_zero_left := fun p => Path.Homotopy.eval_zero _
            map_one_left := fun p => Path.Homotopy.eval_one _ }⟩
  change Continuous (fun p : (I × Path a b) × I =>
    (Path.Homotopy.transRefl p.1.2) (p.1.1, p.2))
  simp only [Path.Homotopy.transRefl, Path.Homotopy.symm_apply, Path.Homotopy.cast_apply]
  exact (continuous_transReflReparam (continuous_id (X := Path a b))).comp
    (f := fun z : (I × Path a b) × I => (z.1.2, (σ z.1.1, z.2))) (by fun_prop)

private theorem prepend_comp {a b c d : X} (p : Path a b) (q : Path b c) :
    (prepend (c := d) (p.trans q)).Homotopic ((prepend p).comp (prepend q)) := by
  refine ⟨{ toFun := fun (s, r) => (Path.Homotopy.transAssoc p q r).eval s
            continuous_toFun := Path.continuous_uncurry_iff.mp ?_
            map_zero_left := fun r => Path.Homotopy.eval_zero _
            map_one_left := fun r => Path.Homotopy.eval_one _ }⟩
  change Continuous (fun z : (I × Path c d) × I =>
    (Path.Homotopy.transAssoc p q z.1.2) (z.1.1, z.2))
  simp only [Path.Homotopy.transAssoc, Path.Homotopy.symm_apply, Path.Homotopy.cast_apply]
  exact (continuous_transAssocReparam (p := fun r : Path c d => p.trans (q.trans r))
    (by fun_prop)).comp (f := fun z : (I × Path c d) × I => (z.1.2, (σ z.1.1, z.2)))
      (by fun_prop)

private theorem append_comp {a b c d : X} (p : Path b c) (q : Path c d) :
    ((append q).comp (append (a := a) p)).Homotopic (append (p.trans q)) := by
  refine ⟨{ toFun := fun (s, r) => (Path.Homotopy.transAssoc r p q).eval s
            continuous_toFun := Path.continuous_uncurry_iff.mp ?_
            map_zero_left := fun r => Path.Homotopy.eval_zero _
            map_one_left := fun r => Path.Homotopy.eval_one _ }⟩
  change Continuous (fun z : (I × Path a b) × I =>
    (Path.Homotopy.transAssoc z.1.2 p q) (z.1.1, z.2))
  simp only [Path.Homotopy.transAssoc, Path.Homotopy.symm_apply, Path.Homotopy.cast_apply]
  exact (continuous_transAssocReparam (p := fun r : Path a b => r.trans (p.trans q))
    (by fun_prop)).comp (f := fun z : (I × Path a b) × I => (z.1.2, (σ z.1.1, z.2)))
      (by fun_prop)

private theorem prepend_homotopic {a b c : X} {p q : Path a b} (H : p.Homotopy q) :
    (prepend (c := c) p).Homotopic (prepend q) := by
  refine ⟨{ toFun := fun (s, r) => (H.eval s).trans r
            continuous_toFun := ?_
            map_zero_left := by intro r; simp [prepend]
            map_one_left := by intro r; simp [prepend] }⟩
  have h : Continuous H.eval := Path.continuous_uncurry_iff.mp H.continuous
  exact (h.comp continuous_fst).path_trans continuous_snd

private theorem append_homotopic {a b c : X} {p q : Path b c} (H : p.Homotopy q) :
    (append (a := a) p).Homotopic (append q) := by
  refine ⟨{ toFun := fun (s, r) => r.trans (H.eval s)
            continuous_toFun := ?_
            map_zero_left := by intro r; simp [append]
            map_one_left := by intro r; simp [append] }⟩
  have h : Continuous H.eval := Path.continuous_uncurry_iff.mp H.continuous
  exact continuous_snd.path_trans (h.comp continuous_fst)

private theorem prepend_cancel {a b c : X} (p : Path a b) :
    ((prepend p).comp (prepend (c := c) p.symm)).Homotopic (ContinuousMap.id _) :=
  (prepend_comp p p.symm).symm.trans
    ((prepend_homotopic (Path.Homotopy.reflTransSymm p).symm).trans prepend_refl)

private theorem append_cancel {a b c : X} (p : Path b c) :
    ((append p.symm).comp (append (a := a) p)).Homotopic (ContinuousMap.id _) :=
  (append_comp p p.symm).trans
    ((append_homotopic (Path.Homotopy.reflTransSymm p).symm).trans append_refl)

private def loopTransport {a b : X} (p : Path a b) : C(Path b b, Path a a) :=
  (append p.symm).comp (prepend p)

/-- Changing the basepoint along a path gives a homotopy equivalence of loop spaces. -/
private def loopTransportEquiv {a b : X} (p : Path a b) : Path b b ≃ₕ Path a a :=
  (ContinuousMap.HomotopyEquiv.mk (prepend p) (prepend p.symm)
    (by simpa using prepend_cancel (c := b) p.symm) (prepend_cancel (c := b) p)).trans
  (ContinuousMap.HomotopyEquiv.mk (append p.symm) (append p)
    (by simpa using append_cancel (a := a) p.symm) (append_cancel (a := a) p))

private theorem loopTransport_natural (f : C(X, Y)) {a b : X} (p : Path a b) :
    (loopsAtImage f a).comp (loopTransport p) =
      (loopTransport (p.map f.continuous)).comp (loopsAtImage f b) := by
  ext r : 1
  change ((p.trans r).trans p.symm).map f.continuous =
    ((p.map f.continuous).trans (r.map f.continuous)).trans (p.map f.continuous).symm
  rw [Path.map_trans, Path.map_trans, Path.map_symm]

private def homotopySegment {f g : C(X, Y)} (H : f.Homotopy g) (x : X) (s : I) :
    Path (f x) (H (s, x)) where
  toFun t := H (s * t, x)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

private def homotopyImageLoop {f g : C(X, Y)} (H : f.Homotopy g) {x : X}
    (s : I) (p : Path x x) : Path (H (s, x)) (H (s, x)) where
  toFun t := H (s, p t)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

private theorem loopMap_homotopic_with_transport {f g : C(X, Y)}
    (H : f.Homotopy g) (x : X) :
    ((loopTransport (H.evalAt x)).comp (loopsAtImage g x)).Homotopic
      (loopsAtImage f x) := by
  have h : (loopsAtImage f x).Homotopic
      ((loopTransport (Path.refl (f x))).comp (loopsAtImage f x)) := by
    have h₀ := (append_refl (a := f x) (b := f x)).comp
      (prepend_refl (a := f x) (b := f x))
    have h₁ : (loopTransport (Path.refl (f x))).Homotopic (ContinuousMap.id _) := by
      simpa [loopTransport] using h₀
    simpa only [ContinuousMap.id_comp] using h₁.symm.comp (Homotopic.refl (loopsAtImage f x))
  refine (h.trans ⟨{
    toFun := fun (s, p) =>
      ((homotopySegment H x s).trans (homotopyImageLoop H s p)).trans
        (homotopySegment H x s).symm
    continuous_toFun := Path.continuous_uncurry_iff.mp ?_
    map_zero_left := ?_
    map_one_left := ?_ }⟩).symm
  · have ha : Continuous fun q : (I × Path x x) × I => homotopySegment H x q.1.1 q.2 := by
      change Continuous fun q : (I × Path x x) × I => H (q.1.1 * q.2, x)
      fun_prop
    have hb : Continuous fun q : (I × Path x x) × I => homotopyImageLoop H q.1.1 q.1.2 q.2 := by
      change Continuous fun q : (I × Path x x) × I => H (q.1.1, q.1.2 q.2)
      fun_prop
    exact Path.trans_continuous_family _ (Path.trans_continuous_family _ ha _ hb) _
      (Path.symm_continuous_family _ ha)
  · intro p
    have ha : (homotopySegment H x 0).cast rfl (H.apply_zero x).symm = Path.refl (f x) := by
      ext t
      change H (0 * t, x) = f x
      simp
    have hb : (homotopyImageLoop H 0 p).cast (H.apply_zero x).symm (H.apply_zero x).symm =
        loopsAtImage f x p := by
      ext t
      change H (0, p t) = f (p t)
      simp
    change (((homotopySegment H x 0).trans (homotopyImageLoop H 0 p)).trans
      (homotopySegment H x 0).symm) = _
    rw [← Path.cast_rfl_rfl (((homotopySegment H x 0).trans (homotopyImageLoop H 0 p)).trans
      (homotopySegment H x 0).symm)]
    rw [Path.cast_trans _ _ rfl (H.apply_zero x).symm rfl,
      Path.cast_trans _ _ rfl (H.apply_zero x).symm (H.apply_zero x).symm,
      Path.cast_symm, ha, hb]
    rfl
  · intro p
    have ha : (homotopySegment H x 1).cast rfl (H.apply_one x).symm = H.evalAt x := by
      ext t
      change H (1 * t, x) = H (t, x)
      rw [one_mul]
    have hb : (homotopyImageLoop H 1 p).cast (H.apply_one x).symm (H.apply_one x).symm =
        loopsAtImage g x p := by
      ext t
      change H (1, p t) = g (p t)
      simp
    change (((homotopySegment H x 1).trans (homotopyImageLoop H 1 p)).trans
      (homotopySegment H x 1).symm) = _
    rw [← Path.cast_rfl_rfl (((homotopySegment H x 1).trans (homotopyImageLoop H 1 p)).trans
      (homotopySegment H x 1).symm)]
    rw [Path.cast_trans _ _ rfl (H.apply_one x).symm rfl,
      Path.cast_trans _ _ rfl (H.apply_one x).symm (H.apply_one x).symm,
      Path.cast_symm, ha, hb]
    rfl

private theorem homotopyInverse_of_homotopic {f g : C(X, Y)}
    (hf : HasHomotopyInverse f) (h : f.Homotopic g) : HasHomotopyInverse g := by
  obtain ⟨r, hL, hR⟩ := hf
  exact ⟨r, ((Homotopic.refl r).comp h.symm).trans hL,
    (h.symm.comp (Homotopic.refl r)).trans hR⟩

private theorem homotopyInverse_of_equiv (e : X ≃ₕ Y) : HasHomotopyInverse e.toFun :=
  ⟨e.invFun, e.left_inv, e.right_inv⟩

private theorem loopsAtImage_self_equiv {f : C(X, X)} (H : (ContinuousMap.id X).Homotopy f)
    (x : X) : HasHomotopyInverse (loopsAtImage f x) := by
  let e := loopTransportEquiv (H.evalAt x)
  have h : (e.toFun.comp (loopsAtImage f x)).Homotopic (ContinuousMap.id _) := by
    change ((loopTransport (H.evalAt x)).comp (loopsAtImage f x)).Homotopic _
    simpa only [loopsAtImage_id] using loopMap_homotopic_with_transport H x
  apply homotopyInverse_of_homotopic (homotopyInverse_of_equiv e.symm)
  apply Homotopic.symm
  have h₀ : (loopsAtImage f x).Homotopic
      ((e.invFun.comp e.toFun).comp (loopsAtImage f x)) := by
    simpa only [ContinuousMap.id_comp] using
      e.left_inv.symm.comp (Homotopic.refl (loopsAtImage f x))
  exact h₀.trans (by
    change ((e.invFun.comp e.toFun).comp (loopsAtImage f x)).Homotopic e.invFun
    rw [ContinuousMap.comp_assoc, ← ContinuousMap.comp_id e.invFun]
    exact (Homotopic.refl e.invFun).comp h)

/-- A homotopy equivalence induces a homotopy equivalence on compact-open loop spaces.
The inverse can move the basepoint, so its action on loops uses the homotopy trace. -/
private theorem loopMap_homotopyInverse {x : X} {y : Y} (f : BasedMap x y)
    (hf : HasHomotopyInverse f.map) : HasHomotopyInverse (loopMap f).map := by
  obtain ⟨f, rfl⟩ := f
  change HasHomotopyInverse (loopsAtImage f x)
  obtain ⟨g, ⟨H⟩, ⟨K⟩⟩ := hf
  let p : Path x (g (f x)) := H.symm.evalAt x
  let L := (loopTransport p).comp (loopsAtImage g (f x))
  have hL : (L.comp (loopsAtImage f x)).Homotopic (ContinuousMap.id _) := by
    change (((loopTransport (H.symm.evalAt x)).comp (loopsAtImage g (f x))).comp
      (loopsAtImage f x)).Homotopic (ContinuousMap.id _)
    rw [ContinuousMap.comp_assoc, ← loopsAtImage_comp, ← loopsAtImage_id x]
    exact loopMap_homotopic_with_transport H.symm x
  have hR : HasHomotopyInverse ((loopsAtImage f x).comp L) := by
    obtain ⟨r, h₀, h₁⟩ := loopsAtImage_self_equiv K.symm (f x)
    let e := loopTransportEquiv (p.map f.continuous)
    let e' : Path (f x) (f x) ≃ₕ Path (f (g (f x))) (f (g (f x))) := ⟨
      loopsAtImage (f.comp g) (f x), r, h₀, h₁⟩
    change HasHomotopyInverse ((loopsAtImage f x).comp
      ((loopTransport p).comp (loopsAtImage g (f x))))
    rw [← ContinuousMap.comp_assoc, loopTransport_natural,
      ContinuousMap.comp_assoc, ← loopsAtImage_comp]
    exact (show HasHomotopyInverse
        ((loopTransport (p.map f.continuous)).comp (loopsAtImage (f.comp g) (f x))) from
        homotopyInverse_of_equiv (e'.trans e))
  obtain ⟨r, _, hr⟩ := hR
  have hr' : ((loopsAtImage f x).comp (L.comp r)).Homotopic (ContinuousMap.id _) := by
    simpa only [ContinuousMap.comp_assoc] using hr
  have hLR : L.Homotopic (L.comp r) := by
    have h₀ : L.Homotopic ((L.comp (loopsAtImage f x)).comp (L.comp r)) := by
      simpa only [ContinuousMap.comp_assoc, ContinuousMap.comp_id] using
        (Homotopic.refl L).comp hr'.symm
    exact h₀.trans (by
      simpa only [ContinuousMap.id_comp] using hL.comp (Homotopic.refl (L.comp r)))
  exact ⟨L, hL, ((Homotopic.refl (loopsAtImage f x)).comp hLR).trans hr'⟩

end LoopSpaces

attribute [local instance] Abelian.hasFiniteBiproducts Specs.C03.categoryValue

/-- Quillen dévissage, on the map of actual Q-based loop spaces induced by the inclusion. -/
theorem quillenDevissage : DevissageSpec.QuillenDevissage.{u,v} := by
  intro A B _ _ _ _ S T hS hT F _ _ hc hF hfil maps
  have hw : IsWeakEquivalence (classifyingSpace.map maps.q.underlying.toCatHom).hom := by
    apply QuillenA.costructuredArrowCriterion
    intro M
    exact (contractible_iff_id_nullhomotopic _).2
      (commaContraction hS hT hc hF maps.q.underlying maps.q.underlying_induced M.obj (hfil M.obj))
  obtain ⟨H, _⟩ := maps.pointing
  have hw' : IsWeakEquivalence maps.bq.map :=
    (Topology.whiteheadCompatibility _).2
      (P202.Topology.weakHomotopyEquivalence_of_homotopic ⟨H⟩
        ((Topology.whiteheadCompatibility _).1 hw))
  rw [maps.space_formula]
  exact loopMap_homotopyInverse maps.bq (Topology.realizationWhitehead _ hw')

/-- Specialization to the chosen functorial K-space map. -/
theorem spaceMap_homotopyInverse {A B : Type u} [Category.{v} A] [Category.{v} B]
    [Abelian A] [Abelian B] {S : ExactStructureData A} {T : ExactStructureData B}
    (hS : IsAbelianExactStructure S) (hT : IsAbelianExactStructure T)
    {F : A ⥤ B} [F.Full] [F.Faithful] (hc : ClosedUnderSubquotients F)
    (hF : Specs.C01.isExactFunctorValue S T F) (hfil : ∀ M : B, FilteredBy F M ⊤) :
    HasHomotopyInverse (QuillenKSpace.spaceMap hF).map :=
  quillenDevissage hS hT hc hF hfil (QuillenKSpace.exactMaps hF)

end KTheoryFoundations.Devissage
