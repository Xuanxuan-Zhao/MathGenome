import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.DegreeDefs

noncomputable section

namespace YeChenII

open DegreeDefsSpec in
def degreeCoordinate_conditional : degreeCoordinate_type := degreeCoordinate

open DegreeDefsSpec in
def localDegreeIn_conditional : localDegreeIn_type := localDegreeIn

open DegreeDefsSpec in
def planeLocalDegree_conditional : planeLocalDegree_type := planeLocalDegree

open DegreeDefsSpec in
def planeSphereLocalDegree_conditional : planeSphereLocalDegree_type := planeSphereLocalDegree

open DegreeDefsSpec in
def spherePlaneLocalDegree_conditional : spherePlaneLocalDegree_type := spherePlaneLocalDegree

open DegreeDefsSpec in
def localDegree_conditional : localDegree_type := localDegree

open DegreeDefsSpec in
def planeCriticalSet_conditional : planeCriticalSet_type := planeCriticalSet

open DegreeDefsSpec in
def planeSphereCriticalSet_conditional : planeSphereCriticalSet_type := planeSphereCriticalSet

open DegreeDefsSpec in
def spherePlaneCriticalSet_conditional : spherePlaneCriticalSet_type := spherePlaneCriticalSet

open DegreeDefsSpec in
def criticalSet_conditional : criticalSet_type := criticalSet

end YeChenII

noncomputable def _root_.«YeChenII».«criticalSet» : _root_.«YeChenII».«DegreeDefsSpec».«criticalSet_type» :=
  @_root_.«YeChenII».«criticalSet_conditional»
noncomputable def _root_.«YeChenII».«degreeCoordinate» : _root_.«YeChenII».«DegreeDefsSpec».«degreeCoordinate_type» :=
  @_root_.«YeChenII».«degreeCoordinate_conditional»
noncomputable def _root_.«YeChenII».«localDegree» : _root_.«YeChenII».«DegreeDefsSpec».«localDegree_type» :=
  @_root_.«YeChenII».«localDegree_conditional»
noncomputable def _root_.«YeChenII».«localDegreeIn» : _root_.«YeChenII».«DegreeDefsSpec».«localDegreeIn_type» :=
  @_root_.«YeChenII».«localDegreeIn_conditional»
noncomputable def _root_.«YeChenII».«planeCriticalSet» : _root_.«YeChenII».«DegreeDefsSpec».«planeCriticalSet_type» :=
  @_root_.«YeChenII».«planeCriticalSet_conditional»
noncomputable def _root_.«YeChenII».«planeLocalDegree» : _root_.«YeChenII».«DegreeDefsSpec».«planeLocalDegree_type» :=
  @_root_.«YeChenII».«planeLocalDegree_conditional»
noncomputable def _root_.«YeChenII».«planeSphereCriticalSet» : _root_.«YeChenII».«DegreeDefsSpec».«planeSphereCriticalSet_type» :=
  @_root_.«YeChenII».«planeSphereCriticalSet_conditional»
noncomputable def _root_.«YeChenII».«planeSphereLocalDegree» : _root_.«YeChenII».«DegreeDefsSpec».«planeSphereLocalDegree_type» :=
  @_root_.«YeChenII».«planeSphereLocalDegree_conditional»
noncomputable def _root_.«YeChenII».«spherePlaneCriticalSet» : _root_.«YeChenII».«DegreeDefsSpec».«spherePlaneCriticalSet_type» :=
  @_root_.«YeChenII».«spherePlaneCriticalSet_conditional»
noncomputable def _root_.«YeChenII».«spherePlaneLocalDegree» : _root_.«YeChenII».«DegreeDefsSpec».«spherePlaneLocalDegree_type» :=
  @_root_.«YeChenII».«spherePlaneLocalDegree_conditional»
