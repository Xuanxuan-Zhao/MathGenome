import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HBar

open scoped Simplicial
namespace JointTopology.Homotopy.Bar

universe u

theorem strings_face (G : Type u) {n : ℕ} (i : Fin (n + 2))
    (x : Fin (n + 2) → G) (j : Fin (n + 1)) :
    (strings G).δ i x j = x (i.succAbove j) := rfl

theorem strings_degeneracy (G : Type u) {n : ℕ} (i : Fin (n + 1))
    (x : Fin (n + 1) → G) (j : Fin (n + 2)) :
    (strings G).σ i x j = x (i.predAbove j) := rfl

noncomputable section
namespace API

def strings_conditional : Expected.stringsType.{u} := @Expected.stringsValue.{u}

def translate_conditional : Expected.translateType.{u} := @Expected.translateValue.{u}

@[instance_reducible]
def orbit_conditional : Expected.orbitType.{u} := @Expected.orbitValue.{u}

def orbits_conditional : Expected.orbitsType.{u} := @Expected.orbitsValue.{u}

def projection_conditional : Expected.projectionType.{u} := @Expected.projectionValue.{u}

def EG_conditional : Expected.EGType.{u} := @Expected.EGValue.{u}

def BG_conditional : Expected.BGType.{u} := @Expected.BGValue.{u}

def barMap_conditional : Expected.barMapType.{u} := @Expected.barMapValue.{u}

def action_conditional : Expected.actionType.{u} := @Expected.actionValue.{u}

def identityVertex_conditional : Expected.identityVertexType.{u} := @Expected.identityVertexValue.{u}

def vertex_conditional : Expected.vertexType.{u} := @Expected.vertexValue.{u}

def Cover_conditional : Expected.CoverType.{u} := @Expected.CoverValue.{u}

end API
end
end JointTopology.Homotopy.Bar

universe v8_closure_abbf9b614bff1575_u0
noncomputable def _root_.«JointTopology».«Homotopy».«Bar».«API».«BG» : _root_.«JointTopology».«Homotopy».«Bar».«Expected».«BGType».{v8_closure_abbf9b614bff1575_u0} :=
  @_root_.«JointTopology».«Homotopy».«Bar».«API».«BG_conditional».{v8_closure_abbf9b614bff1575_u0}
noncomputable def _root_.«JointTopology».«Homotopy».«Bar».«API».«Cover» : _root_.«JointTopology».«Homotopy».«Bar».«Expected».«CoverType».{v8_closure_abbf9b614bff1575_u0} :=
  @_root_.«JointTopology».«Homotopy».«Bar».«API».«Cover_conditional».{v8_closure_abbf9b614bff1575_u0}
noncomputable def _root_.«JointTopology».«Homotopy».«Bar».«API».«EG» : _root_.«JointTopology».«Homotopy».«Bar».«Expected».«EGType».{v8_closure_abbf9b614bff1575_u0} :=
  @_root_.«JointTopology».«Homotopy».«Bar».«API».«EG_conditional».{v8_closure_abbf9b614bff1575_u0}
noncomputable def _root_.«JointTopology».«Homotopy».«Bar».«API».«action» : _root_.«JointTopology».«Homotopy».«Bar».«Expected».«actionType».{v8_closure_abbf9b614bff1575_u0} :=
  @_root_.«JointTopology».«Homotopy».«Bar».«API».«action_conditional».{v8_closure_abbf9b614bff1575_u0}
noncomputable def _root_.«JointTopology».«Homotopy».«Bar».«API».«barMap» : _root_.«JointTopology».«Homotopy».«Bar».«Expected».«barMapType».{v8_closure_abbf9b614bff1575_u0} :=
  @_root_.«JointTopology».«Homotopy».«Bar».«API».«barMap_conditional».{v8_closure_abbf9b614bff1575_u0}
noncomputable def _root_.«JointTopology».«Homotopy».«Bar».«API».«identityVertex» : _root_.«JointTopology».«Homotopy».«Bar».«Expected».«identityVertexType».{v8_closure_abbf9b614bff1575_u0} :=
  @_root_.«JointTopology».«Homotopy».«Bar».«API».«identityVertex_conditional».{v8_closure_abbf9b614bff1575_u0}
noncomputable def _root_.«JointTopology».«Homotopy».«Bar».«API».«orbit» : _root_.«JointTopology».«Homotopy».«Bar».«Expected».«orbitType».{v8_closure_abbf9b614bff1575_u0} :=
  @_root_.«JointTopology».«Homotopy».«Bar».«API».«orbit_conditional».{v8_closure_abbf9b614bff1575_u0}
noncomputable def _root_.«JointTopology».«Homotopy».«Bar».«API».«orbits» : _root_.«JointTopology».«Homotopy».«Bar».«Expected».«orbitsType».{v8_closure_abbf9b614bff1575_u0} :=
  @_root_.«JointTopology».«Homotopy».«Bar».«API».«orbits_conditional».{v8_closure_abbf9b614bff1575_u0}
noncomputable def _root_.«JointTopology».«Homotopy».«Bar».«API».«projection» : _root_.«JointTopology».«Homotopy».«Bar».«Expected».«projectionType».{v8_closure_abbf9b614bff1575_u0} :=
  @_root_.«JointTopology».«Homotopy».«Bar».«API».«projection_conditional».{v8_closure_abbf9b614bff1575_u0}
noncomputable def _root_.«JointTopology».«Homotopy».«Bar».«API».«strings» : _root_.«JointTopology».«Homotopy».«Bar».«Expected».«stringsType».{v8_closure_abbf9b614bff1575_u0} :=
  @_root_.«JointTopology».«Homotopy».«Bar».«API».«strings_conditional».{v8_closure_abbf9b614bff1575_u0}
noncomputable def _root_.«JointTopology».«Homotopy».«Bar».«API».«translate» : _root_.«JointTopology».«Homotopy».«Bar».«Expected».«translateType».{v8_closure_abbf9b614bff1575_u0} :=
  @_root_.«JointTopology».«Homotopy».«Bar».«API».«translate_conditional».{v8_closure_abbf9b614bff1575_u0}
noncomputable def _root_.«JointTopology».«Homotopy».«Bar».«API».«vertex» : _root_.«JointTopology».«Homotopy».«Bar».«Expected».«vertexType».{v8_closure_abbf9b614bff1575_u0} :=
  @_root_.«JointTopology».«Homotopy».«Bar».«API».«vertex_conditional».{v8_closure_abbf9b614bff1575_u0}
