import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayExtensionSection
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayVertexPrism

/-!
# Strong monoidal extension over a parameter simplex

The vertex prism gives a triangle over the initial vertex. Pull it back to
the whole simplex and change the diagonal along the contraction. The change
takes place in the functor quasicategory, so it fixes the other two sides
as simplicial maps. In particular it retains the colimit-preserving side.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u v

namespace GeoVolumeTwo.MotDay.Restriction.Parameter
open Mot MotMappingCore Pointwise Comparison MappingUniversal SSet SSet.HomotopyCategory
variable {C T : SSet.{v}} {x y z : Vertex C}

def objAt (T : SSet.{v}) (x : Vertex C) := (Pointwise.flip T C 0).symm
  (SSet.const x ≫ diagonal Δ[0] C)

def arrow (a : T ⟶ mappingSpace x y) : Edge (objAt T x) (objAt T y) := by
  refine Edge.mk ((Pointwise.flip T C 1).symm (a ≫ forgetEndpoints _ _)) ?_ ?_ <;>
    apply (Pointwise.flip T C 0).injective <;>
    rw [flip_ends, objAt, Equiv.apply_symm_apply, ← Category.assoc]
  · exact congrArg (· ≫ diagonal Δ[0] C) (MappingUniversal.mem a).1
  · exact congrArg (· ≫ diagonal Δ[0] C) (MappingUniversal.mem a).2

lemma unitEdge (x : Vertex C) :
    (Pointwise.flip T C 1).symm (curry (SSet.const x)) = (Edge.id (objAt T x)).edge := by
  change _ = (Mapping T C).σ 0 (objAt T x)
  rw [Equiv.symm_apply_eq, flip_def, ← stdSimplex.σ_comp_yonedaEquiv_symm,
    uncurry_natural_left]
  have h := (Pointwise.flip T C 0).apply_symm_apply (SSet.const x ≫ diagonal Δ[0] C)
  change Pointwise.flip T C 0 (objAt T x) = _ at h
  rw [flip_def, ← uncurry_injective.eq_iff, uncurry_curry, uncurry_natural_left, diagonal, uncurry_curry] at h
  apply congrArg curry
  have k := congrArg ((stdSimplex.σ (0 : Fin 1) ▷ T) ≫ ·) h
  exact k.symm

/-- The two triangles of a square with constant lateral edges have the same
diagonal. Thus a path of arrows with fixed endpoints gives equality in the
homotopy category of the entire functor category. -/
lemma sameClass (a b : T ⟶ mappingSpace x y) (e : T ⟶ Arr (mappingSpace x y))
    (l : e ≫ src _ = a) (r : e ≫ tgt _ = b) :
    homMk (arrow a) = homMk (arrow b) := by
  let w := e ≫ act (forgetEndpoints x y)
  have s : w ≫ src _ = a ≫ forgetEndpoints _ _ := by
    unfold w
    rw [src, ev, ← l]
  have t : w ≫ tgt _ = b ≫ forgetEndpoints _ _ := by
    unfold w
    rw [tgt, ev, ← r]
  have p : w ≫ act (src C) = curry (SSet.const x) := by
    apply uncurry_injective
    rw [act, uncurry_natural_right, uncurry_curry]
    unfold w
    rw [act, uncurry_natural_right, (MappingUniversal.mem (uncurry e)).1]
  have q : w ≫ act (tgt C) = curry (SSet.const y) := by
    apply uncurry_injective
    rw [act, uncurry_natural_right, uncurry_curry]
    unfold w
    rw [act, uncurry_natural_right, (MappingUniversal.mem (uncurry e)).2]
  let d := restrictTo (Square.tri w 0 ≫ edgeRestriction C 1)
    (by rw [(faceEnds _).1, Square.bottom, s, (MappingUniversal.mem a).1] : _ = SSet.const x)
    (by rw [Square.seam, (faceEnds _).2.1, Square.top, t, (MappingUniversal.mem b).2] : _ = SSet.const y)
  have h : homMk (arrow a) ≫ homMk (Edge.id (objAt T y)) = homMk (arrow d) := by
    apply homMk_comp_homMk
    refine Edge.CompStruct.mk ((Pointwise.flip T C 2).symm (Square.tri w 0)) ?_ ?_ ?_
    · rw [face_flip, Square.bottom, s]; rfl
    · rw [face_flip, Square.right, q, unitEdge]
    · rw [face_flip]; rfl
  have k : homMk (Edge.id (objAt T x)) ≫ homMk (arrow b) = homMk (arrow d) := by
    apply homMk_comp_homMk
    refine Edge.CompStruct.mk ((Pointwise.flip T C 2).symm (Square.tri w 1)) ?_ ?_ ?_
    · rw [face_flip, Square.left, p, unitEdge]
    · rw [face_flip, Square.top, t]; rfl
    · rw [face_flip, ← Square.seam]; rfl
  rw [homMk_id, Category.comp_id] at h
  rw [homMk_id, Category.id_comp] at k
  exact h.trans k.symm

/-- Replace the diagonal of the triangle while keeping both short edges
strictly fixed, including their dependence on the parameter. -/
theorem replaceDiagonal [C.Quasicategory] (a : T ⟶ mappingSpace x y)
    (c : T ⟶ mappingSpace y z) (b d : T ⟶ mappingSpace x z)
    (e : T ⟶ Arr (mappingSpace x z)) (l : e ≫ src _ = b) (r : e ≫ tgt _ = d)
    (h : T ⟶ Tri C) (ha : h ≫ edgeRestriction C 2 = a ≫ forgetEndpoints _ _)
    (hc : h ≫ edgeRestriction C 0 = c ≫ forgetEndpoints _ _)
    (hb : h ≫ edgeRestriction C 1 = b ≫ forgetEndpoints _ _) :
    ∃ k : T ⟶ Tri C, k ≫ edgeRestriction C 2 = a ≫ forgetEndpoints _ _ ∧
      k ≫ edgeRestriction C 1 = d ≫ forgetEndpoints _ _ ∧
      k ≫ edgeRestriction C 0 = c ≫ forgetEndpoints _ _ := by
  have m : homMk (arrow a) ≫ homMk (arrow c) = homMk (arrow d) := by
    rw [← sameClass b d e l r]
    apply homMk_comp_homMk
    refine Edge.CompStruct.mk ((Pointwise.flip T C 2).symm h) ?_ ?_ ?_
    · rw [face_flip, ha]; rfl
    · rw [face_flip, hc]; rfl
    · rw [face_flip, hb]; rfl
  obtain ⟨⟨k, p, q, w⟩⟩ := Pointwise.triangle _ _ _ m
  refine ⟨Pointwise.flip T C 2 k, ?_, ?_, ?_⟩ <;>
    apply (Pointwise.flip T C 1).symm.injective <;>
    rw [← face_flip, Equiv.symm_apply_apply]
  · exact p
  · exact w
  · exact q

/-- The two given faces determine the endpoints of the third face. -/
lemma thirdEdge (a : T ⟶ mappingSpace x y) (b : T ⟶ mappingSpace x z)
    (h : T ⟶ Tri C) (l : h ≫ edgeRestriction C 2 = a ≫ forgetEndpoints _ _)
    (r : h ≫ edgeRestriction C 1 = b ≫ forgetEndpoints _ _) :
    ∃ c : T ⟶ mappingSpace y z, h ≫ edgeRestriction C 0 = c ≫ forgetEndpoints _ _ := by
  exact ⟨restrictTo (h ≫ edgeRestriction _ 0)
    (by rw [← (faceEnds h).2.2, l, (MappingUniversal.mem a).2])
    (by rw [← (faceEnds h).2.1, r, (MappingUniversal.mem b).2]), rfl⟩

end GeoVolumeTwo.MotDay.Restriction.Parameter

namespace GeoVolumeTwo.MotDay.Restriction
open Mot Mot.Day MotMappingCore Pointwise Comparison MappingUniversal SSet
variable {F G E : SymmetricMonoidal.{v}} {T U : SSet.{v+1}} {j : Vertex (strong F G)}
    {b : T ⟶ strong F E} {h : T ⟶ Mapping Δ[2] Monoidal.Ambient.{v}}

lemma Family.pre (w : Family.{u, v} j b h) (p : U ⟶ T) :
    Family.{u, v} j (p ≫ b) (p ≫ h) := by
  refine ⟨by rw [Category.assoc, w.1, comp_const], by rw [Category.assoc, w.2.1, Category.assoc], ?_⟩
  intro t
  rw [Category.assoc]
  exact w.2.2 (p.app _ t)

theorem Family.transport (w : Family.{u, v} j b h) (d : T ⟶ strong F E)
    (e : T ⟶ Arr (strong F E)) (l : e ≫ src _ = b) (r : e ≫ tgt _ = d) :
    ∃ k, Family.{u, v} j d k := by
  have : Categories.{v}.Quasicategory := MotCategoriesQuasi.quasi
  have : Monoidal.Ambient.{v}.Quasicategory := MotMappingCore.exponentials.2 _ _
  let a : T ⟶ strong F G := SSet.const j
  have ha : h ≫ edgeRestriction _ 2 = a ≫ forgetEndpoints _ _ := by rw [w.1, const_comp]
  obtain ⟨c, hc⟩ := Parameter.thirdEdge a b h ha w.2.1
  obtain ⟨k, p, q, t⟩ := Parameter.replaceDiagonal a c b d e l r h ha hc w.2.1
  refine ⟨k, p.trans (ha.symm.trans w.1), q, ?_⟩
  rw [t, ← hc]
  exact w.2.2

/-- Contract the parameter simplex to its initial vertex, then transport
the resulting triangle back along the given family of arrows. -/
theorem ofVertices (j : Vertex (strong F G))
    (lift : ∀ x : Vertex (strong F E), ∃ h, Family.{u, v} j (SSet.const (X := Δ[0]) x) h)
    (n : ℕ) (b : Δ[n] ⟶ strong F E) : ∃ h, Family.{u, v} j b h := by
  obtain ⟨e, x, l, r⟩ := MappingUniversal.contract' n b
  obtain ⟨h, w⟩ := lift x
  have q := w.pre (SSet.const (X := Δ[n]) (stdSimplex.obj₀Equiv.symm 0))
  rw [comp_const] at q
  exact q.transport b e l r

end GeoVolumeTwo.MotDay.Restriction

namespace GeoVolumeTwo.MotDay.Restriction.PrismData
open Mot Mot.Day
variable {F G E : SymmetricMonoidal.{v}} {T : SSet.{v+1}}

private lemma edge_iff (s : arities ⊗ (Δ[2] ⊗ T) ⟶ Categories.{v}) (i : Fin 3)
    (z : T ⟶ Mapping Δ[1] Monoidal.Ambient.{v}) :
    curry (curry s) ≫ edgeRestriction _ i = z ↔ restrictFace s i = diagram z := by
  rw [curryFace, ← uncurry_injective.eq_iff, uncurry_curry,
    ← uncurry_injective.eq_iff, uncurry_curry]
  rfl

/-- Translate all three conditions on a family into restrictions of its prism. -/
theorem family_iff (j : Vertex (strong F G)) (b : T ⟶ strong F E)
    (s : arities ⊗ (Δ[2] ⊗ T) ⟶ Categories.{v}) :
    Family.{u, v} j b (curry (curry s)) ↔
      restrictFace s 2 = diagram (fixed j _) ∧
      restrictFace s 1 = diagram (b ≫ forgetEndpoints _ _) ∧
      allowed.{u, v} (curry (curry (restrictFace s 0))) G E := by
  unfold Family
  rw [curryFace s 0, edge_iff, edge_iff]

/-- Recover a family in the mapping space directly from the two prescribed
faces and the unary evaluations of a prism. -/
theorem family_of_probe {n : ℕ} (j : Vertex (strong F G)) (b : Δ[n] ⟶ strong F E)
    (s : Initial.whole n ⟶ Categories.{v})
    (l : restrictFace s 2 = Initial.left j n) (r : restrictFace s 1 = Initial.right b)
    (w : ∀ t : Vertex (Δ[n] : SSet.{v+1}), ∃ g : value G.val 1 ⟶ value E.val 1,
      Monoidal.Realizes (SSet.yonedaEquiv (Initial.probe t ≫ restrictFace s 0)) g ∧
        Relations.Preserves.{v, u} g) :
    Family.{u, v} j b (curry (curry s)) := by
  exact (family_iff j b s).mpr ⟨l, r, Initial.test s j b l r w⟩

end GeoVolumeTwo.MotDay.Restriction.PrismData

namespace GeoVolumeTwo.MotDay.Restriction
open Mot Mot.Day MotYonedaFree.Transport SSet
variable {F G E : SymmetricMonoidal.{v}} {T : SSet.{v+1}} {j : Vertex (strong F G)}
    {b : T ⟶ strong F E} {h : T ⟶ Mapping Δ[2] Monoidal.Ambient.{v}}

lemma unaryFace (h : T ⟶ Mapping Δ[2] Monoidal.Ambient.{v}) (t : Vertex T) (i : Fin 3) :
    Categories.δ i (SSet.yonedaEquiv (unname (h.app _ t) ≫ Monoidal.ev)) =
    SSet.yonedaEquiv (unname ((h ≫ edgeRestriction _ i).app _ t) ≫ Monoidal.ev) := by
  apply SSet.yonedaEquiv.symm.injective
  rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  change _ = unname ((edgeRestriction _ i).app _ (h.app _ t)) ≫ _
  rw [unname, unname, ← const_comp (h.app _ t) (edgeRestriction _ i), edgeRestriction, uncurry_pre_app]
  rfl

theorem Family.compare (w : Family.{u, v} j b h) (t : Vertex T)
    {f : value F.val 1 ⟶ value G.val 1} (hf : component (F := F) (G := G) j f)
    {r : value F.val 1 ⟶ value E.val 1} (hr : component (F := F) (G := E) (b.app _ t) r)
    {c : Vertex (strong G E)} {p : value G.val 1 ⟶ value E.val 1}
    (hc : (forgetEndpoints _ _).app _ c = (h ≫ edgeRestriction _ 0).app _ t)
    (hp : component (F := G) (G := E) c p) : NaturallyEquivalent r (f ≫ p) := by
  apply Transitions.triangleRealizes (SSet.yonedaEquiv (unname (h.app _ t) ≫ Monoidal.ev))
  · rw [unaryFace, w.1, SSet.const_app]
    exact hf
  · rw [unaryFace, ← hc]
    exact hp
  · rw [unaryFace, w.2.1]
    exact hr

/-- Every admissible third edge uses the same models, also for maps dropping inputs. -/
theorem Family.models (w : Family.{u, v} j b h) (t : Vertex T)
    {f : value F.val 1 ⟶ value G.val 1} (hf : component (F := F) (G := G) j f)
    {g : value G.val 1 ⟶ value E.val 1} (M : Unary.Models.{u, v} j f (b.app _ t) g) :
    ∃ (c : Vertex (strong G E)) (p : value G.val 1 ⟶ value E.val 1),
      (forgetEndpoints _ _).app _ c = (h ≫ edgeRestriction _ 0).app _ t ∧
      component (F := G) (G := E) c p ∧ Relations.Preserves.{v, u} p ∧
      NaturallyEquivalent p g ∧
      ∀ {n k : ℕ} (ψ : Fin n → Option (Fin k)),
        ∃ d, Monoidal.Realizes (Transitions.diagonal (F := G) (G := E) c ψ) d ∧
          NaturallyEquivalent d (Unary.extensionModel (G := G) E g ψ) := by
  obtain ⟨c, p, hc, hp, pres⟩ := w.2.2 t
  obtain ⟨_, ⟨r, hr, _⟩, _, _, _, _, uniq⟩ := M
  obtain ⟨e, q⟩ := uniq p pres r hr (Transitions.rev (w.compare t hf hr hc hp))
  exact ⟨c, p, hc, hp, pres, e, q c hp⟩

/-- A vertex prism supplies the constant family. The contraction argument
changes its diagonal to the specified simplex without changing the third edge. -/
theorem extensionSection : Expected.extensionSection.{u, v} := by
  intro X hX hs F e he y hr hy hd G q j f hq hj hnat hg cg hf hres E he' ce
  apply ofVertices j
  intro x
  obtain ⟨s, l, r, w⟩ :=
    vertexPrism.{u, v} X hs F e he y hr hy hd G q j f hq hj hnat hg cg hf hres E he' ce x
  exact ⟨_, PrismData.family_of_probe j (SSet.const x) s l r w⟩

end GeoVolumeTwo.MotDay.Restriction
